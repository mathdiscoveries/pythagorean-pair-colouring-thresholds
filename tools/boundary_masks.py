"""Reproduce the range proofs and square masks from the two pinned colourings."""

# Standard Library
import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
NAMESPACE = 'PythagoreanPairColouringThresholds.Boundary'
CASES = [
    ('Leg', 3, 1079, 'L1079-3',
     'deb2aa1b3663ecc404afffd0054e708161d7f5ef7ee36e0538c5087b5f027472'),
    ('Pair', 4, 509, 'P509-4',
     'fada4d7b0782fe693bc72a19f734049bd26ddd3508449796f4aebc4fef741cd3'),
]


def write_module(out, name, lines):
    (out / (name + '.lean')).write_text('\n'.join(lines) + '\n')


def mask_definition(name, vertices):
    masks = [0] * 64
    for x in vertices:
        quotient, residue = divmod(x*x, 64)
        masks[residue] |= 1 << quotient
    return [f'def {name} : Nat → Nat', *[
        f'  | {r} => 0x{value:X}' for r, value in enumerate(masks) if value
    ], '  | _ => 0']


def render_data(out, name, colours, palette, max_root):
    module = name + 'Mask'
    src = ['module', f'public import {NAMESPACE}.Mask',
           '@[expose] public section', 'set_option autoImplicit false',
           'namespace ' + module]
    src += mask_definition('squares', range(1, max_root + 1))
    for c in range(palette):
        vertices = (x for x in range(1, len(colours)) if colours[x] == c)
        src += mask_definition(f'colour{c}', vertices)
    src += ['def bank : Nat → Nat → Nat']
    src += [f'  | {c} => colour{c}' for c in range(palette)]
    src += ['  | _ => fun _ => 0', f'def entries : Array (Fin {palette}) := #[']
    for start in range(0, len(colours), 48):
        end = ',' if start + 48 < len(colours) else ']'
        src.append('  ' + ', '.join(map(str, colours[start:start+48])) + end)
    check = '  BoundaryMask.contains cls (x*x) && BoundaryMask.separated (x*x) squares cls'
    if name == 'Pair':
        check += ' && BoundaryMask.separated (x*x) cls squares'
    src += [f'def colour (x : Nat) : Fin {palette} := entries[x]?.getD 0',
            'def squareMember (x : Nat) : Bool := BoundaryMask.contains squares (x*x)',
            'def row (x : Nat) : Bool :=', '  let cls := bank (colour x).val',
            check, 'end ' + module]
    write_module(out, module, src)


def join_proofs(names):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f'(BoundaryMask.join {join_proofs(names[:mid])} {join_proofs(names[mid:])})'


def render_checks(out, module, group, predicate, upper):
    names = []
    for start in range(1, upper, 32):
        end = min(start + 32, upper)
        name = f'{group}{start:04}'
        names.append(name)
        write_module(out, name, [
            'module', f'public import {NAMESPACE}.{module}', 'public section',
            'set_option autoImplicit false', 'set_option maxRecDepth 8192',
            'set_option maxHeartbeats 4000000', 'namespace ' + module,
            f'theorem {name} : BoundaryMask.Covers {predicate} {start} {end} :=',
            '  BoundaryMask.covers_of_check (by decide +kernel)', 'end ' + module,
        ])
    imports = [f'public import {NAMESPACE}.{n}' for n in names]
    write_module(out, group, [
        'module', *imports, 'public section', 'set_option autoImplicit false',
        'namespace ' + module,
        f'theorem all{group} : BoundaryMask.Covers {predicate} 1 {upper} :=',
        '  ' + join_proofs(names), 'end ' + module,
    ])


def render(certificates, out):
    out.mkdir(parents=True, exist_ok=True)
    for name, palette, n, stem, pin in CASES:
        raw = (certificates / (stem + '.colouring.json')).read_bytes()
        if hashlib.sha256(raw).hexdigest() != pin:
            raise ValueError('colouring SHA-256 mismatch: ' + stem)
        colours = [0, *json.loads(raw)]
        if len(colours) != n+1 or not all(
                type(c) is int and 0 <= c < palette for c in colours):
            raise ValueError('invalid colour or table length: ' + stem)
        max_root = isqrt(2*n*n)
        render_data(out, name, colours, palette, max_root)
        render_checks(out, name + 'Mask', name + 'Rows', 'row', n+1)
        render_checks(out, name + 'Mask', name + 'Squares', 'squareMember',
                      max_root+1)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-i', '--input', type=Path, default=LEAN.parent / 'certificates',
                        help='directory containing the pinned JSON colourings')
    parser.add_argument('-o', '--output', type=Path,
                        default=LEAN / 'PythagoreanPairColouringThresholds' / 'Boundary',
                        help='Lean module output directory')
    args = parser.parse_args()
    render(args.input, args.output)
