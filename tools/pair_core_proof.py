"""Render an ordered RUP trace as propositional Lean proofs on the committed CNF."""

# Standard Library
import argparse
import hashlib
import json
import lzma
import re
from math import isqrt
from pathlib import Path

# First Party
from leg_core_proof import balanced, clause_type, derive, initial_conjunction

LEAN = Path(__file__).resolve().parents[1]
LIBRARY = 'PythagoreanPairColouringThresholds'
PREFIX = LIBRARY + '.Pair154.'
# The no-extension trace uses only the original graph-colouring variables.
INPUT_DIRS = {
    'P510-4-core154.cnf.xz': 'certificates',
    'P510-4-core154.lrat.xz': 'certificates-noext',
}
PINS = {'P510-4-core154.cnf.xz': 'fe0936375eb2b737fa819381498b53a68fbcfbcef17dee0f951759cdab370e0b', 'P510-4-core154.lrat.xz': 'eb8fc1bae35c67f2374bf89cc57c9003d6d2168b0b3eeb3ce7163c7ffaff2cd5'}
NAMESPACE = 'Pair154Certificate'


def read_lines(name):
    data = (LEAN.parent / INPUT_DIRS[name] / name).read_bytes()
    expected = PINS[name]
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError('input SHA-256 mismatch: ' + name)
    return lzma.decompress(data).decode().splitlines()


def write_module(out, name, imported, declarations):
    if imported != 'Init':
        imported = PREFIX + imported
    header = f'module\npublic import {imported}\n\n@[expose] public section\nset_option autoImplicit false\nset_option maxRecDepth 16384\nset_option maxHeartbeats 10000000\nnamespace {NAMESPACE}\n'
    (out / (name + '.lean')).write_text(
        header + '\n\n'.join(declarations) + '\nend ' + NAMESPACE + '\n'
    )


def render_graph(out, imported, clauses):
    vertices = [(row[0] - 1) // 4 + 1 for row in clauses if row[0] > 0]
    assert vertices == sorted(set(vertices)) and len(vertices) == 154
    source = [
        'module',
        f'public import {PREFIX}{imported}',
        '@[expose] public section',
        'set_option autoImplicit false',
        'set_option maxRecDepth 16384',
        'set_option maxHeartbeats 10000000',
        'namespace Pair154Certificate',
        'def vertices : List Nat := ' + str(vertices),
        'def atom (f : Nat → Fin 4) (i : Nat) : Prop :=',
        '  (f ((i - 1) / 4 + 1)).val = (i - 1) % 4',
        'private theorem oneOfFour : ∀ c : Fin 4, c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by',
        '  decide +kernel',
        'private theorem cannotShare (a b : Fin 4) (ne : a ≠ b) (c : Nat) :',
        '    (¬ a.val = c) ∨ (¬ b.val = c) := by',
        '  by_cases ha : a.val = c',
        '  · exact Or.inr (fun hb => ne (Fin.ext (ha.trans hb.symm)))',
        '  · exact Or.inl ha',
        'theorem impossibleColouring (f : Nat → Fin 4)',
        '    (proper : ∀ x ∈ vertices, ∀ y ∈ vertices, ∀ z : Nat,',
        '      x < y → (x*x + y*y = z*z ∨ y*y = x*x + z*z) → f x ≠ f y) : False := by',
    ]
    for x in vertices:
        source.append(f'  have mem{x} : {x} ∈ vertices := by decide +kernel')
    proofs = []
    edges = set()
    vertex_clauses = []
    for row in clauses:
        decoded = [divmod(abs(lit) - 1, 4) for lit in row]
        if all(lit > 0 for lit in row):
            x = decoded[0][0] + 1
            assert decoded == [(x - 1, c) for c in range(4)] and x in vertices
            vertex_clauses.append(x)
            proofs.append(f'oneOfFour (f {x})')
            continue
        assert len(row) == 2 and all(lit < 0 for lit in row)
        (xm, c), (ym, d) = decoded
        x, y = xm + 1, ym + 1
        z = isqrt(x * x + y * y)
        if z*z != x*x + y*y:
            z = isqrt(y*y - x*x)
        assert (
            x in vertices
            and y in vertices
            and x < y
            and c == d
            and (z*z == x*x + y*y or y*y == x*x + z*z)
        )
        if (x, y) not in edges:
            source.append(
                f'  have edge{x}_{y} := proper {x} mem{x} {y} mem{y} {z} (by decide +kernel) (by decide +kernel)'
            )
            edges.add((x, y))
        proofs.append(f'cannotShare (f {x}) (f {y}) edge{x}_{y} {c}')
    assert (
        vertex_clauses == vertices and len(edges) == 658 and len(proofs) == 2786
    )
    source += [
        '  apply unsat (atom f)',
        '  exact ' + balanced(proofs),
        'end Pair154Certificate',
    ]
    (out / 'Pair154Graph.lean').write_text('\n'.join(source) + '\n')


def render(out):
    out.mkdir(parents=True, exist_ok=True)
    cnf = read_lines('P510-4-core154.cnf.xz')
    trace = read_lines('P510-4-core154.lrat.xz')
    _, _, variables, count = cnf[0].split()
    available = {}
    for i, line in enumerate(cnf[1:], 1):
        xs = [int(v) for v in line.split()]
        assert xs[-1] == 0 and all(
            0 < abs(x) <= int(variables) for x in xs[:-1]
        )
        available[i] = xs[:-1]
    assert len(available) == int(count) == 2786
    projections = {}
    formula = initial_conjunction(list(available.items()), projections)
    base = ['def SourceCNF (v : Nat → Prop) : Prop := ' + formula]
    for i, xs in available.items():
        base.append(
            f'theorem step{i} (v : Nat → Prop) (input : SourceCNF v) : {clause_type(xs)} := {projections[i]}'
        )
    input_clauses = list(available.values())
    modules = ['Pair154Input']
    write_module(out, modules[0], 'Init', base)
    block = []
    empty = None
    additions = 0

    def flush():
        name = f'Pair154Part{len(modules):03d}'
        write_module(out, name, modules[-1], block)
        modules.append(name)
        block.clear()

    for line in trace:
        xs = line.split()
        if xs[1] == 'd':
            for clause in xs[2:-1]:
                available.pop(int(clause), None)
            continue
        values = [int(x) for x in xs]
        index = values[0]
        split = values.index(0, 1)
        row, hints = values[1:split], values[split + 1 : -1]
        assert (
            index not in available
            and values[-1] == 0
            and all(h > 0 for h in hints)
        )
        block.append(derive(index, row, hints, available))
        available[index] = row
        additions += 1
        if not row:
            empty = index
        if len(block) == 24:
            flush()
    assert empty is not None
    block.append(
        f'theorem unsat (v : Nat → Prop) : ¬ SourceCNF v := step{empty} v'
    )
    flush()
    render_graph(out, modules[-1], input_clauses)
    modules.append('Pair154Graph')
    (out / 'modules.txt').write_text('\n'.join(modules) + '\n')
    (out / 'Verify.lean').write_text(f'import {PREFIX}Pair154Graph\n#print axioms {NAMESPACE}.unsat\n#print axioms {NAMESPACE}.impossibleColouring\n')
    return {
        'clauses': int(count),
        'nominal_variables': int(variables),
        'trace_actions': len(trace),
        'derived_clauses': additions,
        'empty_id': empty,
        'modules': len(modules),
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        '-o',
        '--out',
        type=Path,
        default=LEAN / LIBRARY / 'Pair154',
        help='Lean module output directory (default: the bundled Pair154 directory)',
    )
    args = parser.parse_args()
    print(json.dumps(render(args.out), sort_keys=True))
