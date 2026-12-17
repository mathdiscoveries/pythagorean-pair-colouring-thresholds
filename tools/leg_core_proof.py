"""Render an ordered RUP trace as propositional Lean proofs on the committed CNF."""

# Standard Library
import argparse
import hashlib
import json
import lzma
import re
from math import isqrt
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
LIBRARY = 'PythagoreanPairColouringThresholds'
PREFIX = LIBRARY + '.Leg99.'
CERTIFICATES = LEAN.parent / 'certificates'
PINS = {
    'L1080-3-core99.cnf.xz': '68f4451262886148d7d7e522336d3a52840a6286910aab5b6acaea54992959fc',
    'L1080-3-core99.lrat.xz': 'ff46c65a919dd69fc34556e6fb71450bdd8ff6fa674d59ef141661ee6adf4c2b',
}
NAMESPACE = 'Leg99Certificate'


def read_lines(name):
    data = (CERTIFICATES / name).read_bytes()
    expected = PINS[name]
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError('input SHA-256 mismatch: ' + name)
    return lzma.decompress(data).decode().splitlines()


def literal(value):
    return f'v {value}' if value > 0 else f'(¬ v {-value})'


def clause_type(row):
    return ' ∨ '.join(map(literal, row)) or 'False'


def initial_conjunction(rows, projections, path='input'):
    if len(rows) == 1:
        index, row = rows[0]
        projections[index] = path
        return '(' + clause_type(row) + ')'
    middle = len(rows) // 2
    left = initial_conjunction(rows[:middle], projections, path + '.1')
    right = initial_conjunction(rows[middle:], projections, path + '.2')
    return '(' + left + ' ∧ ' + right + ')'


def injection(index, size):
    out = 'z' if index == size - 1 else '(Or.inl z)'
    for _ in range(index):
        out = '(Or.inr ' + out + ')'
    return out


def resolve_hint(row, unit, known, proof):
    def branch(value, variable):
        if value == unit:
            return variable
        opposite = known[-value]
        contradiction = (
            opposite + ' ' + variable
            if value > 0
            else variable + ' ' + opposite
        )
        return '(False.elim (' + contradiction + '))'

    def traverse(i, term):
        if i == len(row) - 1:
            return branch(row[i], term)
        return (
            '(Or.elim '
            + term
            + ' (fun z => '
            + branch(row[i], 'z')
            + ') (fun tail => '
            + traverse(i + 1, 'tail')
            + '))'
        )

    return traverse(0, proof) if row else proof


def derive(index, row, hints, available):
    known = {}
    lines = [
        f'theorem step{index} (v : Nat → Prop) (input : SourceCNF v) : {clause_type(row)} := by'
    ]
    if row:
        lines += ['  apply Classical.byContradiction', '  intro denied']
    for i, lit in enumerate(row):
        name = f'h{i}'
        value = 'fun z => denied ' + injection(i, len(row))
        if lit < 0:
            value = 'Classical.byContradiction (' + value + ')'
        lines.append(f'  have {name} : {literal(-lit)} := {value}')
        known[-lit] = name
    for i, h in enumerate(hints):
        clause = available[h]
        if any(x in known for x in clause):
            continue
        unknown = [x for x in clause if -x not in known]
        if len(unknown) > 1:
            raise ValueError(f'non-unit hint {h} for clause {index}')
        unit = unknown[0] if unknown else None
        expr = resolve_hint(clause, unit, known, f'(step{h} v input)')
        if unit is None:
            lines.append('  exact ' + expr)
            needed = set()
            retained = []
            for line in reversed(lines):
                binding = re.match(r'  have ([hu][0-9]+) :', line)
                if binding and binding[1] not in needed:
                    continue
                retained.append(line)
                needed.update(re.findall(r'\b[hu][0-9]+\b', line))
            return '\n'.join(reversed(retained))
        name = f'u{i}'
        lines.append(f'  have {name} : {literal(unit)} := {expr}')
        known[unit] = name
    raise ValueError(f'no contradiction for clause {index}')


def write_module(out, name, imported, declarations):
    if imported != 'Init':
        imported = PREFIX + imported
    header = f'module\npublic import {imported}\n\n@[expose] public section\nset_option autoImplicit false\nset_option maxRecDepth 16384\nset_option maxHeartbeats 10000000\nnamespace {NAMESPACE}\n'
    (out / (name + '.lean')).write_text(
        header + '\n\n'.join(declarations) + '\nend ' + NAMESPACE + '\n'
    )


def balanced(parts):
    if len(parts) == 1:
        return parts[0]
    mid = len(parts) // 2
    return '⟨' + balanced(parts[:mid]) + ', ' + balanced(parts[mid:]) + '⟩'


def render_graph(out, imported, clauses):
    vertices = [(row[0] - 1) // 3 + 1 for row in clauses if row[0] > 0]
    assert vertices == sorted(set(vertices)) and len(vertices) == 99
    source = [
        'module',
        f'public import {PREFIX}{imported}',
        '@[expose] public section',
        'set_option autoImplicit false',
        'set_option maxRecDepth 16384',
        'set_option maxHeartbeats 10000000',
        'namespace Leg99Certificate',
        'def vertices : List Nat := ' + str(vertices),
        'def atom (f : Nat → Fin 3) (i : Nat) : Prop :=',
        '  (f ((i - 1) / 3 + 1)).val = (i - 1) % 3',
        'private theorem oneOfThree : ∀ c : Fin 3, c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by',
        '  decide +kernel',
        'private theorem cannotShare (a b : Fin 3) (ne : a ≠ b) (c : Nat) :',
        '    (¬ a.val = c) ∨ (¬ b.val = c) := by',
        '  by_cases ha : a.val = c',
        '  · exact Or.inr (fun hb => ne (Fin.ext (ha.trans hb.symm)))',
        '  · exact Or.inl ha',
        'theorem impossibleColouring (f : Nat → Fin 3)',
        '    (proper : ∀ x ∈ vertices, ∀ y ∈ vertices, ∀ z : Nat,',
        '      x < y → x*x + y*y = z*z → f x ≠ f y) : False := by',
    ]
    for x in vertices:
        source.append(f'  have mem{x} : {x} ∈ vertices := by decide +kernel')
    proofs = []
    edges = set()
    vertex_clauses = []
    for row in clauses:
        decoded = [divmod(abs(lit) - 1, 3) for lit in row]
        if all(lit > 0 for lit in row):
            x = decoded[0][0] + 1
            assert decoded == [(x - 1, c) for c in range(3)] and x in vertices
            vertex_clauses.append(x)
            proofs.append(f'oneOfThree (f {x})')
            continue
        assert len(row) == 2 and all(lit < 0 for lit in row)
        (xm, c), (ym, d) = decoded
        x, y = xm + 1, ym + 1
        z = isqrt(x * x + y * y)
        assert (
            x in vertices
            and y in vertices
            and x < y
            and c == d
            and z * z == x * x + y * y
        )
        if (x, y) not in edges:
            source.append(
                f'  have edge{x}_{y} := proper {x} mem{x} {y} mem{y} {z} (by decide +kernel) (by decide +kernel)'
            )
            edges.add((x, y))
        proofs.append(f'cannotShare (f {x}) (f {y}) edge{x}_{y} {c}')
    assert (
        vertex_clauses == vertices and len(edges) == 235 and len(proofs) == 804
    )
    source += [
        '  apply unsat (atom f)',
        '  exact ' + balanced(proofs),
        'end Leg99Certificate',
    ]
    (out / 'Leg99Graph.lean').write_text('\n'.join(source) + '\n')


def render(out):
    out.mkdir(parents=True, exist_ok=True)
    cnf = read_lines('L1080-3-core99.cnf.xz')
    trace = read_lines('L1080-3-core99.lrat.xz')
    _, _, variables, count = cnf[0].split()
    available = {}
    for i, line in enumerate(cnf[1:], 1):
        xs = [int(v) for v in line.split()]
        assert xs[-1] == 0 and all(
            0 < abs(x) <= int(variables) for x in xs[:-1]
        )
        available[i] = xs[:-1]
    assert len(available) == int(count) == 804
    projections = {}
    formula = initial_conjunction(list(available.items()), projections)
    base = ['def SourceCNF (v : Nat → Prop) : Prop := ' + formula]
    for i, xs in available.items():
        base.append(
            f'theorem step{i} (v : Nat → Prop) (input : SourceCNF v) : {clause_type(xs)} := {projections[i]}'
        )
    input_clauses = list(available.values())
    modules = ['Leg99Input']
    write_module(out, modules[0], 'Init', base)
    block = []
    empty = None
    additions = 0

    def flush():
        name = f'Leg99Part{len(modules):03d}'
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
    modules.append('Leg99Graph')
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
        default=LEAN / LIBRARY / 'Leg99',
        help='Lean module output directory (default: the bundled Leg99 directory)',
    )
    args = parser.parse_args()
    print(json.dumps(render(args.out), sort_keys=True))
