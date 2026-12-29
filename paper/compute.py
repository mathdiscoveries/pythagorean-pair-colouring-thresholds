"""Hermetic exact computation and verification script for
'Exact finite colouring thresholds for Pythagorean pairs and leg pairs'.

Pure Python standard library only. Deterministic integer/set verification of:
  1. Edge generators for both P_N and L_N: bounded Euclid parametrization
     and divisor factorizations of x^2 agree at N = 1500, and pairwise isqrt
     agrees with them at N = 4, 5, 40, 105, 510 and 1080.
  2. Edge counts, triangle counts, K_4 counts, capped third-side losses,
     first K_4 in P (N = 600), and first Euler brick in L (N = 240).
  3. Hand-proof witnesses: P_4/P_5, L_39 forest decomposition and L_40 5-cycle,
     and the 11-vertex 20-edge vertex-critical P[S] forcing chain plus all 11
     single-vertex deletion 3-colourings and edge-criticality count.
  4. Chromatic-core graph invariants (K_154 in P_510, K_99 in L_1080).
  5. Live edge-by-edge verification of all boundary colourings (P_4, P_104,
     P_509, L_39, L_1079) and frontier colourings (L_4319 via mod-4 lift,
     L_10000, and P_640) with zero conflicts.
"""

from __future__ import annotations

from collections import defaultdict
import json
import math
from pathlib import Path

try:
    from ouropen_emit import Emitter, format_tex_int
except ImportError:

    def format_tex_int(n: int) -> str:
        """Format an integer with LaTeX comma grouping above four digits."""
        sign = "-" if n < 0 else ""
        digits = str(abs(n))
        if len(digits) <= 4:
            return sign + digits
        groups = []
        while digits:
            groups.append(digits[-3:])
            digits = digits[:-3]
        return sign + "{,}".join(reversed(groups))

    class Emitter:
        """Minimal stand-in for ouropen_emit.Emitter (same output schema)."""

        def __init__(self, out_path: str | None = None) -> None:
            self.out_path = out_path or "numbers.json"
            self.values: dict[str, dict[str, object]] = {}
            self.tables: dict[str, str] = {}
            self.checks: list[dict[str, object]] = []

        def emit(self, key: str, value, *, note: str = "", **kwargs):
            if key in self.values:
                raise ValueError(f"duplicate key: {key!r}")
            self.values[key] = {
                "key": key,
                "raw": str(value),
                "tex": kwargs.get("tex")
                or (
                    format_tex_int(value)
                    if isinstance(value, int)
                    else str(value)
                ),
                "note": note,
            }
            return value

        def check(self, name: str, condition: bool, detail: str = "") -> None:
            ok = bool(condition)
            self.checks.append({"name": name, "ok": ok, "detail": detail})
            if not ok:
                raise AssertionError(f"compute check failed ({name}): {detail}")

        def save(self) -> str:
            payload = {
                "schema": "paper-numbers-v1",
                "values": {k: self.values[k] for k in sorted(self.values)},
                "tables": {k: self.tables[k] for k in sorted(self.tables)},
                "checks": self.checks,
            }
            with open(self.out_path, "w", encoding="utf-8") as fh:
                fh.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
            return self.out_path


HERE = Path(__file__).resolve().parent
DATA = HERE / "data"

S_OBST = [16, 20, 25, 36, 48, 60, 63, 65, 80, 84, 105]
K154 = [
    32, 33, 35, 36, 39, 40, 42, 44, 45, 48, 50, 51, 52, 55, 56, 60, 63, 64, 65,
    70, 72, 75, 77, 78, 80, 84, 85, 87, 88, 90, 91, 96, 99, 100, 102, 104, 105,
    108, 112, 116, 117, 119, 120, 125, 126, 128, 130, 132, 135, 136, 140, 144,
    145, 150, 153, 156, 160, 165, 168, 169, 170, 175, 176, 180, 185, 187, 189,
    192, 195, 198, 200, 204, 205, 208, 210, 216, 220, 221, 224, 225, 231, 232,
    234, 240, 250, 252, 255, 260, 261, 264, 265, 270, 272, 273, 275, 280, 288,
    290, 297, 300, 305, 306, 308, 312, 315, 319, 320, 325, 330, 336, 340, 348,
    350, 351, 352, 357, 360, 364, 365, 370, 375, 377, 378, 384, 385, 390, 396,
    400, 408, 410, 416, 420, 425, 429, 432, 435, 440, 442, 444, 445, 450, 455,
    468, 476, 480, 481, 485, 493, 495, 500, 504, 505, 507, 510,
]
K99 = [
    95, 104, 108, 120, 140, 144, 153, 160, 165, 168, 171, 176, 180, 189, 192,
    195, 198, 204, 216, 225, 228, 231, 240, 252, 260, 264, 270, 273, 280, 288,
    300, 308, 315, 320, 330, 336, 350, 352, 360, 384, 385, 396, 405, 420, 429,
    432, 440, 448, 450, 455, 462, 468, 480, 495, 504, 520, 528, 532, 540, 560,
    567, 576, 594, 595, 600, 624, 630, 640, 660, 672, 693, 700, 702, 704, 720,
    728, 756, 768, 770, 792, 800, 825, 840, 855, 880, 896, 900, 910, 924, 936,
    945, 960, 975, 1001, 1008, 1050, 1056, 1071, 1080,
]


def is_sq(n: int) -> bool:
    if n <= 0:
        return False
    r = math.isqrt(n)
    return r * r == n


def edges_euclid(N: int, family: str) -> set[tuple[int, int]]:
    es: set[tuple[int, int]] = set()
    for m in range(2, N + 1):
        for t in range(1, m):
            if ((m - t) & 1) == 0 or math.gcd(m, t) != 1:
                continue
            p = m * m - t * t
            q = 2 * m * t
            r = m * m + t * t
            s = p if p < q else q
            if s > N:
                continue
            mx = q if p < q else p
            d = 1
            while d * s <= N:
                if d * mx <= N:
                    es.add((d * s, d * mx))
                if family == "P" and d * r <= N:
                    es.add((d * s, d * r))
                    es.add((d * mx, d * r))
                d += 1
    return es


def edges_divisors(N: int, family: str) -> set[tuple[int, int]]:
    spf = list(range(N + 1))
    for i in range(2, math.isqrt(N) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
    es: set[tuple[int, int]] = set()
    for x in range(1, N + 1):
        n = x
        facs: list[tuple[int, int]] = []
        while n > 1:
            p = spf[n]
            c = 0
            while not (n % p):
                n //= p
                c += 1
            facs.append((p, 2 * c))
        divs = [1]
        for p, exp in facs:
            cur = []
            pe = 1
            for _ in range(exp + 1):
                for d in divs:
                    cur.append(d * pe)
                pe *= p
            divs = cur
        xx = x * x
        for d in divs:
            if d >= x:
                continue
            e = xx // d
            if (e - d) & 1:
                continue
            a = (e - d) // 2
            if 1 <= a <= N and a != x:
                es.add((x, a) if x < a else (a, x))
            if family == "P":
                h = (e + d) // 2
                if 1 <= h <= N and h != x:
                    es.add((x, h) if x < h else (h, x))
    return es


def edges_brute(N: int, family: str) -> set[tuple[int, int]]:
    es: set[tuple[int, int]] = set()
    for x in range(1, N + 1):
        xx = x * x
        for y in range(x + 1, N + 1):
            yy = y * y
            if is_sq(xx + yy) or (family == "P" and is_sq(yy - xx)):
                es.add((x, y))
    return es


def edges_capped(
    es: set[tuple[int, int]], N: int, family: str
) -> set[tuple[int, int]]:
    out = set()
    for x, y in es:
        if family == "P" and is_sq(y * y - x * x):
            out.add((x, y))
        else:
            s = x * x + y * y
            r = math.isqrt(s)
            if r * r == s and r <= N:
                out.add((x, y))
    return out


def count_cliques(verts: list[int], es: set[tuple[int, int]]):
    adj: dict[int, set[int]] = defaultdict(set)
    for u, v in es:
        adj[u].add(v)
        adj[v].add(u)
    tris = []
    for u in verts:
        for v in adj[u]:
            if v > u:
                for w in adj[u] & adj[v]:
                    if w > v:
                        tris.append((u, v, w))
    k4s = []
    for u, v, w in tris:
        for z in adj[u] & adj[v] & adj[w]:
            if z > w:
                k4s.append((u, v, w, z))
    return adj, sorted(tris), sorted(k4s)


def is_3_colourable(verts: list[int], es: list[tuple[int, int]]) -> bool:
    adj: dict[int, list[int]] = {v: [] for v in verts}
    for u, v in es:
        adj[u].append(v)
        adj[v].append(u)
    order = sorted(verts, key=lambda v: -len(adj[v]))
    col: dict[int, int] = {}

    def dfs(idx: int) -> bool:
        if idx == len(order):
            return True
        v = order[idx]
        used = {col[u] for u in adj[v] if u in col}
        for c in (0, 1, 2):
            if c not in used:
                col[v] = c
                if dfs(idx + 1):
                    return True
                del col[v]
        return False

    return dfs(0)


def main() -> None:
    em = Emitter()

    # 1. Euclid = divisors at N = 1500; brute isqrt at six endpoints
    p1500 = edges_euclid(1500, "P")
    l1500 = edges_euclid(1500, "L")

    def restrict(es: set[tuple[int, int]], N: int) -> set[tuple[int, int]]:
        return {(u, v) for u, v in es if v <= N}

    em.check(
        "generators_euclid_eq_divisors_1500",
        p1500 == edges_divisors(1500, "P") and l1500 == edges_divisors(1500, "L"),
        "Euclid and divisor generators agree identically at N=1500",
    )
    for N in (4, 5, 40, 105, 510, 1080):
        em.check(
            f"generators_brute_eq_{N}",
            restrict(p1500, N) == edges_brute(N, "P")
            and restrict(l1500, N) == edges_brute(N, "L"),
            f"Brute pairwise isqrt agrees with Euclid at N={N}",
        )

    p3, p4, p5 = restrict(p1500, 3), restrict(p1500, 4), restrict(p1500, 5)
    p104, p105 = restrict(p1500, 104), restrict(p1500, 105)
    p509, p510 = restrict(p1500, 509), restrict(p1500, 510)
    p600, p640 = restrict(p1500, 600), restrict(p1500, 640)
    l3, l4 = restrict(l1500, 3), restrict(l1500, 4)
    l39, l40 = restrict(l1500, 39), restrict(l1500, 40)
    l240 = restrict(l1500, 240)
    l1079, l1080 = restrict(l1500, 1079), restrict(l1500, 1080)

    em.check("k1_edge_counts", len(p3) == 0 and len(p4) == 1 and len(l3) == 0 and len(l4) == 1)
    em.check("p5_edge_count", len(p5) == 3)

    _, tri_p5, k4_p5 = count_cliques(list(range(1, 6)), p5)
    _, tri_p105, k4_p105 = count_cliques(list(range(1, 106)), p105)
    _, tri_p510, k4_p510 = count_cliques(list(range(1, 511)), p510)
    _, tri_l40, k4_l40 = count_cliques(list(range(1, 41)), l40)
    _, tri_l240, _ = count_cliques(list(range(1, 241)), l240)
    _, tri_l1080, k4_l1080 = count_cliques(list(range(1, 1081)), l1080)
    _, _, k4_p600 = count_cliques(list(range(1, 601)), p600)

    em.check("p5_unique_triangle", tri_p5 == [(3, 4, 5)] and len(k4_p5) == 0)
    em.check(
        "all_thresholds_k4_free",
        len(k4_p105) == 0 and len(k4_p510) == 0 and len(k4_l40) == 0 and len(k4_l1080) == 0,
    )
    em.check("l40_triangle_free", len(tri_l40) == 0)

    em.emit("e_p104", len(p104), note="Edges in P_104")
    em.emit("e_p105", len(p105), note="Edges in P_105")
    em.emit("tri_p105", len(tri_p105), note="Triangles in P_105")
    em.emit("e_p509", len(p509), note="Edges in P_509")
    em.emit("e_p510", len(p510), note="Edges in P_510")
    em.emit("tri_p510", len(tri_p510), note="Triangles in P_510")
    em.emit("e_l39", len(l39), note="Edges in L_39")
    em.emit("e_l40", len(l40), note="Edges in L_40")
    em.emit("e_l1079", len(l1079), note="Edges in L_1079")
    em.emit("e_l1080", len(l1080), note="Edges in L_1080")
    em.emit("tri_l1080", len(tri_l1080), note="Triangles in L_1080")
    em.emit("e_p1500", len(p1500), note="Edges in P_1500")
    em.emit("e_l1500", len(l1500), note="Edges in L_1500")

    # Smallest K_4 in P and smallest Euler brick in L
    min_k4 = min(k4_p600, key=lambda q: q[3])
    em.check("first_k4_exact", min_k4 == (360, 480, 481, 600))
    em.emit("first_k4_n", min_k4[3], note="Smallest N with K_4 in P_N")
    em.emit("first_k4_a", min_k4[0], note="First vertex of smallest K_4 in P")
    em.emit("first_k4_b", min_k4[1], note="Second vertex of smallest K_4 in P")
    em.emit("first_k4_c", min_k4[2], note="Third vertex of smallest K_4 in P")

    first_eb = min(tri_l240, key=lambda t: t[2])
    em.check(
        "first_euler_brick_exact",
        first_eb == (44, 117, 240) and all(t[2] == 240 for t in tri_l240),
    )
    em.emit("first_eb_a", first_eb[0], note="First edge of smallest Euler brick")
    em.emit("first_eb_b", first_eb[1], note="Second edge of smallest Euler brick")
    em.emit("first_eb_c", first_eb[2], note="Third edge of smallest Euler brick")

    # 2. Capped third side (Remark 1)
    l40_cap = edges_capped(l40, 40, "L")
    p105_cap = edges_capped(p105, 105, "P")
    p510_cap = edges_capped(p510, 510, "P")
    l1080_cap = edges_capped(l1080, 1080, "L")

    em.check("l40_cap_exact", len(l40_cap) == 16 and (30, 40) in (l40 - l40_cap) and (9, 40) in (l40 - l40_cap))
    em.emit("e_p105_cap", len(p105_cap), note="Edges in capped P_105 (z <= 105)")
    em.emit("e_p510_cap", len(p510_cap), note="Edges in capped P_510 (z <= 510)")
    em.emit("e_p510_lost", len(p510) - len(p510_cap), note="Edges lost in P_510 when capping z <= 510")
    em.emit("e_l1080_cap", len(l1080_cap), note="Edges in capped L_1080 (z <= 1080)")
    em.emit("e_l1080_lost", len(l1080) - len(l1080_cap), note="Edges lost in L_1080 when capping z <= 1080")

    # 3. Hand proofs: L_39 decomposition & 5-cycle
    prim_39 = sorted(
        (
            min(m * m - t * t, 2 * m * t),
            max(m * m - t * t, 2 * m * t),
            m * m + t * t,
        )
        for m in range(2, 9)
        for t in range(1, m)
        if (m - t) % 2 == 1 and math.gcd(m, t) == 1 and max(m * m - t * t, 2 * m * t) <= 39
    )
    em.check("l39_six_primitives", len(prim_39) == 6)
    adj39: dict[int, set[int]] = defaultdict(set)
    for u, v in l39:
        adj39[u].add(v)
        adj39[v].add(u)
    seen, comps = set(), []
    for v in range(1, 40):
        if v not in seen and adj39[v]:
            st, comp = [v], []
            seen.add(v)
            while st:
                cur = st.pop()
                comp.append(cur)
                for nb in adj39[cur]:
                    if nb not in seen:
                        seen.add(nb)
                        st.append(nb)
            comps.append(sorted(comp))
    iso39 = 39 - sum(len(c) for c in comps)
    em.check("l39_forest_decomp", len(comps) == 4 and sorted(len(c) for c in comps) == [2, 5, 6, 8])
    col1_set = {4, 8, 12, 20, 24, 28, 30, 36}
    em.check("l39_explicit_2col", all((u in col1_set) != (v in col1_set) for u, v in l39))
    em.emit("l39_iso", iso39, note="Isolated vertices in L_39")
    em.emit("l39_col0_cnt", 39 - len(col1_set), note="Colour-0 vertices in explicit L_39 2-colouring")

    cyc = [(9, 12, 15), (12, 16, 20), (16, 30, 34), (30, 40, 50), (40, 9, 41)]
    em.check(
        "l40_five_cycle",
        all(x * x + y * y == h * h and (min(x, y), max(x, y)) in l40 for x, y, h in cyc),
    )

    # 4. Hand proof P[S]: 11 vertices, 20 edges, forcing chain, vertex-criticality
    s_set = set(S_OBST)
    ps_edges = sorted((u, v) for u, v in p105 if u in s_set and v in s_set)
    n_pairs_s = math.comb(len(S_OBST), 2)
    third_sides = [
        (
            u,
            v,
            math.isqrt(u * u + v * v) if is_sq(u * u + v * v) else math.isqrt(v * v - u * u),
        )
        for u, v in ps_edges
    ]
    outside_s = sorted(z for _, _, z in third_sides if z not in s_set)
    exceed_105 = [(u, v, z) for u, v, z in third_sides if z > 105]
    em.check("ps_20_edges", len(ps_edges) == 20 and len(outside_s) == 8 and len(exceed_105) == 2)
    em.check(
        "ps_exceed_105_exact",
        exceed_105 == [(36, 105, 111), (80, 84, 116)],
    )

    col = {60: 0, 63: 1, 65: 2}
    steps = [
        (16, 63, 65),
        (25, 60, 65),
        (20, 16, 25),
        (48, 20, 60),
        (80, 48, 60),
        (36, 48, 60),
        (105, 36, 63),
        (84, 63, 105),
    ]
    for v, u, w in steps:
        em.check(
            f"ps_force_{v}",
            (min(v, u), max(v, u)) in ps_edges
            and (min(v, w), max(v, w)) in ps_edges
            and col[u] != col[w],
        )
        col[v] = 3 - col[u] - col[w]
    em.check("ps_conflict_80_84", (80, 84) in ps_edges and col[80] == col[84])

    del_ok = sum(
        1
        for v in S_OBST
        if is_3_colourable(
            [x for x in S_OBST if x != v],
            [(a, b) for a, b in ps_edges if a != v and b != v],
        )
    )
    noncrit_edges = [
        e for e in ps_edges if not is_3_colourable(S_OBST, [x for x in ps_edges if x != e])
    ]
    em.check("ps_vertex_critical", del_ok == len(S_OBST))
    em.check("ps_single_noncrit_edge", noncrit_edges == [(60, 63)])
    # Explicit edge-by-edge check of every printed row in Table 3 (A-2).
    table3_rows = {
        16: {20: "A", 25: "B", 36: "B", 48: "C", 60: "A", 63: "B", 65: "C", 80: "B", 84: "A", 105: "C"},
        20: {16: "A", 25: "B", 36: "B", 48: "C", 60: "A", 63: "B", 65: "C", 80: "B", 84: "A", 105: "C"},
        25: {16: "A", 20: "B", 36: "B", 48: "C", 60: "A", 63: "B", 65: "C", 80: "B", 84: "A", 105: "C"},
        36: {16: "A", 20: "B", 25: "C", 48: "C", 60: "A", 63: "C", 65: "B", 80: "B", 84: "A", 105: "B"},
        48: {16: "A", 20: "B", 25: "C", 36: "B", 60: "A", 63: "C", 65: "B", 80: "C", 84: "B", 105: "A"},
        60: {16: "A", 20: "B", 25: "A", 36: "A", 48: "C", 63: "B", 65: "C", 80: "B", 84: "A", 105: "C"},
        63: {16: "A", 20: "B", 25: "A", 36: "A", 48: "C", 60: "B", 65: "C", 80: "A", 84: "B", 105: "C"},
        65: {16: "A", 20: "B", 25: "A", 36: "B", 48: "A", 60: "C", 63: "B", 80: "B", 84: "A", 105: "C"},
        80: {16: "A", 20: "B", 25: "C", 36: "B", 48: "C", 60: "A", 63: "C", 65: "B", 84: "B", 105: "A"},
        84: {16: "A", 20: "B", 25: "C", 36: "B", 48: "C", 60: "A", 63: "C", 65: "B", 80: "B", 105: "A"},
        105: {16: "A", 20: "B", 25: "C", 36: "B", 48: "C", 60: "A", 63: "C", 65: "B", 80: "B", 84: "A"},
    }
    t3_ok = set(table3_rows.keys()) == set(S_OBST) and all(
        set(row.keys()) == set(S_OBST) - {v}
        and set(row.values()) <= {"A", "B", "C"}
        and all(row[a] != row[b] for a, b in ps_edges if a != v and b != v)
        for v, row in table3_rows.items()
    )
    em.check("table3_printed_deletions_valid", t3_ok, "All 11 printed Table 3 deletion 3-colourings conflict-free")
    em.emit("ps_pairs", n_pairs_s, note="Total unordered pairs in 11-vertex S")
    em.emit("ps_nonedges", n_pairs_s - len(ps_edges), note="Non-edges in P[S]")
    em.emit("ps_crit_edges", len(ps_edges) - len(noncrit_edges), note="Critical edges in P[S]")

    # 5. Chromatic cores P[K_154] and L[K_99]
    k154_set = set(K154)
    es154 = {(u, v) for u, v in p510 if u in k154_set and v in k154_set}
    adj154, tri154, k4_154 = count_cliques(K154, es154)
    deg154 = [len(adj154[v]) for v in K154]
    em.check(
        "k154_invariants",
        len(K154) == 154 and min(K154) == 32 and max(K154) == 510 and min(deg154) == 4 and len(k4_154) == 0,
    )
    em.emit("k154_e", len(es154), note="Edges in P[K_154]")
    em.emit("k154_tri", len(tri154), note="Triangles in P[K_154]")
    em.emit("k154_dmean", f"{2 * len(es154) / len(K154):.2f}", note="Mean degree of P[K_154]")
    em.emit("k154_dmax", max(deg154), note="Max degree of P[K_154]")

    k99_set = set(K99)
    es99 = {(u, v) for u, v in l1080 if u in k99_set and v in k99_set}
    adj99, tri99, k4_99 = count_cliques(K99, es99)
    deg99 = [len(adj99[v]) for v in K99]
    em.check(
        "k99_invariants",
        len(K99) == 99 and min(K99) == 95 and max(K99) == 1080 and min(deg99) == 3 and max(deg99) == 8 and len(tri99) == 4 and len(k4_99) == 0,
    )
    em.emit("k99_e", len(es99), note="Edges in L[K_99]")
    em.emit("k99_dmean", f"{2 * len(es99) / len(K99):.2f}", note="Mean degree of L[K_99]")

    # 6. Live edge-by-edge verification of all boundary & frontier colourings
    loaded_cols: dict[str, list[int]] = {}
    for fname, N, k, es in [
        ("P4-2.colouring.json", 4, 2, p4),
        ("P104-3.colouring.json", 104, 3, p104),
        ("P509-4.colouring.json", 509, 4, p509),
        ("L39-2.colouring.json", 39, 2, l39),
        ("L1079-3.colouring.json", 1079, 3, l1079),
        ("P640-5.colouring.json", 640, 5, p640),
    ]:
        arr = json.loads((DATA / fname).read_text(encoding="utf-8"))
        loaded_cols[fname] = arr
        conflicts = sum(1 for u, v in es if arr[u - 1] == arr[v - 1])
        em.check(
            f"colouring_{fname}",
            len(arr) == N and set(arr) <= set(range(k)) and conflicts == 0,
            f"{fname}: N={len(arr)}, k={len(set(arr))}, conflicts={conflicts}",
        )

    # Mod-4 lift of L_1079 to L_4319 and Lean L_10000 4-colouring
    c_l1079 = loaded_cols["L1079-3.colouring.json"]
    c_p509 = loaded_cols["P509-4.colouring.json"]
    c_p640 = loaded_cols["P640-5.colouring.json"]
    c_l4319 = [3 if (n % 4) != 0 else c_l1079[(n // 4) - 1] for n in range(1, 4320)]
    l10000_edges = edges_divisors(10000, "L")
    l4319_edges = {(u, v) for u, v in l10000_edges if v <= 4319}
    conf_l4319 = sum(1 for u, v in l4319_edges if c_l4319[u - 1] == c_l4319[v - 1])
    em.check("colouring_L4319_mod4_lift", len(c_l4319) == 4319 and len(set(c_l4319)) == 4 and conf_l4319 == 0)

    raw_l10000 = (DATA / "L10000-4.colouring.txt").read_text(encoding="utf-8").strip()
    c_l10000 = [int(ch) for ch in raw_l10000]
    conf_l10000 = sum(1 for u, v in l10000_edges if c_l10000[u - 1] == c_l10000[v - 1])
    em.check("colouring_L10000_lean", len(c_l10000) == 10000 and set(c_l10000) == {0, 1, 2, 3} and conf_l10000 == 0)

    em.emit("mod4_bound_m4", len(c_l4319) + 1, note="Mod-4 scaling bound 4 * M_3")
    em.emit("e_l4319", len(l4319_edges), note="Edges in L_4319")
    em.emit("e_l10000", len(l10000_edges), note="Edges in L_10000")
    em.emit("e_p640", len(p640), note="Edges in P_640")
    em.emit("n_p640", len(c_p640), note="Explicit 5-colouring range for P_N")
    em.emit("vars_p510", (len(c_p509) + 1) * len(set(c_p509)), note="CNF vertex-colour variable count 510 x 4")
    em.check("box1_instant_witness_check", verify_box1_witness())

    em.save()


def verify_box1_witness() -> bool:
    """Execute the Box 1 instant witness check verbatim."""
    from math import isqrt
    sq = lambda n: n > 0 and isqrt(n) ** 2 == n
    pe = lambda x, y: (x < y or y < x) and (sq(x*x + y*y) or sq(abs(x*x - y*y)))
    cyc = [(9,12,15),(12,16,20),(16,30,34),(30,40,50),(40,9,41)]
    assert all(x*x + y*y == h*h for x, y, h in cyc)
    S = [16, 20, 25, 36, 48, 60, 63, 65, 80, 84, 105]
    assert sum(pe(x,y) for i,x in enumerate(S) for y in S[i+1:]) == 20
    assert pe(60,63) and pe(60,65) and pe(63,65); c = {60:0, 63:1, 65:2}
    for v, u, w in [(16, 63, 65), (25, 60, 65), (20, 16, 25), (48, 20, 60),
                    (80, 48, 60), (36, 48, 60), (105, 36, 63), (84, 63, 105)]:
        assert pe(v,u) and pe(v,w) and not (c[u] == c[w]); c[v] = 3 - c[u] - c[w]
    assert pe(80, 84) and c[80] == c[84]  # forced conflict: P[S] not 3-colourable
    return True


if __name__ == "__main__":
    main()
