#!/usr/bin/env python3
"""Generate publication-grade 300-DPI figures for
'Exact finite colouring thresholds for Pythagorean pairs and leg pairs'."""

from __future__ import annotations

import math
from collections import defaultdict
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
import numpy as np

OUT_DIR = Path(__file__).resolve().parent

NAVY = "#1B365D"
BLUE = "#2B6CB0"
TEAL = "#1F7A7A"
ORANGE = "#D97706"
RED = "#C53030"
PURPLE = "#6B46C1"
SLATE = "#4A5568"
BORDER = "#CBD5E0"
GREEN = "#2F855A"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "axes.edgecolor": "#4A5568",
    "axes.linewidth": 0.8,
    "savefig.facecolor": "white",
    "figure.facecolor": "white",
})


def is_sq(n: int) -> bool:
    if n <= 0:
        return False
    r = math.isqrt(n)
    return r * r == n


def build_edges(N: int):
    p_edges, l_edges = [], []
    for x in range(1, N + 1):
        xx = x * x
        for y in range(x + 1, N + 1):
            yy = y * y
            s = xx + yy
            rs = math.isqrt(s)
            is_leg = (rs * rs == s)
            is_diff = is_sq(yy - xx)
            if is_leg:
                l_edges.append((x, y))
            if is_leg or is_diff:
                p_edges.append((x, y))
    return p_edges, l_edges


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


def make_hero():
    """Figure 1 (Graphical Abstract): 1:1 print-scale (6.2 in wide x 1.48 in tall, all fonts >= 8.5pt -> >= 8.1pt at 315 ppi, concise summary)."""
    fig, ax = plt.subplots(figsize=(6.2, 1.48), dpi=300)
    fig.subplots_adjust(left=0.005, right=0.995, top=0.99, bottom=0.01)
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 24.5)
    ax.axis("off")

    # Left panel: P_N
    p_box = FancyBboxPatch((0.6, 0.8), 48.2, 22.8, boxstyle="round,pad=0.4,rounding_size=1.0",
                           facecolor="#F0F5FA", edgecolor=BLUE, linewidth=1.05)
    ax.add_patch(p_box)
    ax.text(24.7, 21.5, "Pythagorean pair graph $P_N$",
            fontsize=8.8, fontweight="bold", color=NAVY, ha="center", va="center")

    # Mini P5 triangle
    tri_pos = {3: (4.4, 9.6), 4: (11.2, 9.6), 5: (7.8, 16.0)}
    tri_col = {3: BLUE, 4: ORANGE, 5: RED}
    for u, v in [(3, 4), (4, 5), (3, 5)]:
        ax.plot([tri_pos[u][0], tri_pos[v][0]], [tri_pos[u][1], tri_pos[v][1]],
                color=NAVY, lw=1.35, zorder=2)
    for v, (x, y) in tri_pos.items():
        ax.scatter([x], [y], s=195, color=tri_col[v], edgecolor="white", lw=0.9, zorder=4)
        ax.text(x, y, str(v), color="white", fontsize=8.5, fontweight="bold", ha="center", va="center", zorder=5)
    ax.text(7.8, 3.8, "$N_2 = 5$\n$K_3$ (3-4-5)", fontsize=8.5, ha="center", va="center",
            color=NAVY, fontweight="bold", linespacing=1.15)

    # Mini P[S] 11-vertex obstruction
    s_pos = {
        60: (21.6, 14.0), 63: (26.0, 14.0), 65: (23.8, 18.2),
        16: (28.0, 17.8), 25: (19.6, 17.8), 20: (17.2, 14.5),
        48: (17.6, 10.6), 80: (20.6, 8.2), 36: (23.8, 10.8),
        105: (28.6, 10.8), 84: (27.0, 8.2),
    }
    s_col = {60: BLUE, 16: BLUE, 105: BLUE, 63: ORANGE, 25: ORANGE, 48: ORANGE,
             65: TEAL, 20: TEAL, 36: TEAL, 80: RED, 84: RED}
    s_edges = [
        (60, 63), (60, 65), (63, 65), (16, 63), (16, 65), (25, 60), (25, 65),
        (16, 20), (20, 25), (20, 48), (48, 80), (60, 80), (36, 48), (36, 60),
        (36, 105), (63, 105), (63, 84), (84, 105), (80, 84), (48, 60),
    ]
    for u, v in s_edges:
        is_conf = {u, v} == {80, 84}
        ax.plot([s_pos[u][0], s_pos[v][0]], [s_pos[u][1], s_pos[v][1]],
                color=RED if is_conf else "#718096", lw=1.8 if is_conf else 0.7, zorder=2)
    for v, (x, y) in s_pos.items():
        ax.scatter([x], [y], s=42, color=s_col[v], edgecolor="white", lw=0.55, zorder=4)
    ax.text(23.2, 3.8, "$N_3 = 105$\n11v / 20e $P[S]$", fontsize=8.5, ha="center", va="center",
            color=NAVY, fontweight="bold", linespacing=1.15)

    # P[K154] card
    k154_box = FancyBboxPatch((33.4, 7.2), 14.2, 11.8, boxstyle="round,pad=0.3,rounding_size=0.7",
                              facecolor="white", edgecolor=PURPLE, linewidth=1.0)
    ax.add_patch(k154_box)
    ax.text(40.5, 16.5, "$P[K_{154}]$", fontsize=8.8, fontweight="bold", color=PURPLE, ha="center", va="center")
    ax.text(40.5, 12.6, "154v, 658e\n$0\\ K_4$", fontsize=8.5, color=SLATE, ha="center", va="center", linespacing=1.15)
    ax.text(40.5, 8.7, "$\\chi = 5$", fontsize=8.6, fontweight="bold", color=RED, ha="center", va="center")
    ax.text(40.5, 3.8, "$N_4 = 510$\nRUP core", fontsize=8.5, ha="center", va="center",
            color=NAVY, fontweight="bold", linespacing=1.15)

    # Right panel: L_N
    l_box = FancyBboxPatch((51.2, 0.8), 48.2, 22.8, boxstyle="round,pad=0.4,rounding_size=1.0",
                           facecolor="#F0FAF8", edgecolor=TEAL, linewidth=1.05)
    ax.add_patch(l_box)
    ax.text(75.3, 21.5, "Leg-pair graph $L_N$ (legs only)",
            fontsize=8.8, fontweight="bold", color="#134E4A", ha="center", va="center")

    # 5-cycle in L_40 (large circles so 2-digit labels sit cleanly inside)
    ang = np.linspace(np.pi / 2, np.pi / 2 - 2 * np.pi, 6)[:-1]
    cyc_v = [9, 12, 16, 30, 40]
    cx, cy, rad = 59.6, 13.4, 4.9
    c_pos = {v: (cx + rad * np.cos(a), cy + rad * np.sin(a)) for v, a in zip(cyc_v, ang)}
    c_col = {9: BLUE, 12: ORANGE, 16: BLUE, 30: ORANGE, 40: RED}
    hyps = [(9, 12), (12, 16), (16, 30), (30, 40), (40, 9)]
    for u, v in hyps:
        is_new = 40 in (u, v)
        ax.plot([c_pos[u][0], c_pos[v][0]], [c_pos[u][1], c_pos[v][1]],
                color=RED if is_new else TEAL, lw=1.6 if is_new else 1.15,
                ls="--" if is_new else "-", zorder=2)
    for v, (x, y) in c_pos.items():
        ax.scatter([x], [y], s=235, color=c_col[v], edgecolor="white", lw=0.85, zorder=4)
        ax.text(x, y, str(v), color="white", fontsize=8.5, fontweight="bold", ha="center", va="center", zorder=5)
    ax.text(59.6, 3.8, "$M_2 = 40$\n5-cycle $C_5$", fontsize=8.5, ha="center", va="center",
            color="#134E4A", fontweight="bold", linespacing=1.15)

    # L[K99] card
    k99_box = FancyBboxPatch((68.2, 7.2), 14.4, 11.8, boxstyle="round,pad=0.3,rounding_size=0.7",
                             facecolor="white", edgecolor=TEAL, linewidth=1.0)
    ax.add_patch(k99_box)
    ax.text(75.4, 16.5, "$L[K_{99}]$", fontsize=8.8, fontweight="bold", color=TEAL, ha="center", va="center")
    ax.text(75.4, 12.6, "99v, 235e\n4 triangles", fontsize=8.5, color=SLATE, ha="center", va="center", linespacing=1.15)
    ax.text(75.4, 8.7, "$\\chi = 4$", fontsize=8.6, fontweight="bold", color=RED, ha="center", va="center")
    ax.text(75.4, 3.8, "$M_3 = 1080$\nRUP core", fontsize=8.5, ha="center", va="center",
            color="#134E4A", fontweight="bold", linespacing=1.15)

    # Scaling & open card
    sc_box = FancyBboxPatch((84.6, 7.2), 13.8, 11.8, boxstyle="round,pad=0.3,rounding_size=0.7",
                            facecolor="#FFFBEB", edgecolor=ORANGE, linewidth=0.9, linestyle="--")
    ax.add_patch(sc_box)
    ax.text(91.5, 16.5, "Scaling", fontsize=8.7, fontweight="bold", color="#92400E", ha="center", va="center")
    ax.text(91.5, 11.6, "$M_{k+1}\\geq 4M_k$\n$M_4 > 10^4$", fontsize=8.5, color="#78350F", ha="center", va="center", linespacing=1.22)
    ax.text(91.5, 3.8, "Open:\n$N_5, M_4$", fontsize=8.5, ha="center", va="center",
            color="#92400E", fontweight="bold", linespacing=1.15)

    fig.savefig(OUT_DIR / "hero_pythagorean_thresholds.png", dpi=300)
    plt.close(fig)


def make_architecture():
    """Figure 2: Discovery & Pure-Kernel Verification Pipeline."""
    fig, ax = plt.subplots(figsize=(8.6, 2.35), dpi=300)
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 36)
    ax.axis("off")

    def box(x, y, w, h, title, body, fc, ec, tc=NAVY):
        p = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.45,rounding_size=1.0",
                           facecolor=fc, edgecolor=ec, linewidth=1.15)
        ax.add_patch(p)
        ax.text(x + w / 2, y + h - 3.6, title, fontsize=7.6, fontweight="bold",
                color=tc, ha="center", va="center")
        ax.text(x + w / 2, y + (h - 5.6) / 2 + 0.3, body, fontsize=6.5, color="#2D3748",
                ha="center", va="center", linespacing=1.32)

    box(0.8, 10.6, 21.8, 23.4, "1. Graph Definition\n& 3 Edge Generators",
        "Unrestricted third side $z$\n• Exact pairwise isqrt\n• Euclid $(m,t,d)$, $m \\leq N$\n• Divisors of $x^2$ (factoring)\nAll 3 agree identically",
        "#EFF6FF", BLUE, NAVY)

    box(26.2, 10.6, 22.0, 23.4, "2. Dual Search &\nHand Obstructions",
        "Lower halves ($T{-}1$) & frontier:\nBoundary colourings + $L_{10000}$\nUpper halves ($T$):\n• Hand: $K_3$, $C_5$, 11v $P[S]$\n• SAT: kissat $\\to$ LRAT\n  (drat-trim + cake_lpr)",
        "#FEFCE8", ORANGE, "#92400E")

    box(51.4, 10.6, 23.0, 23.4, "3. Pure-Kernel\nLean 4 Replay",
        "Zero external SAT trust:\n• Boundary & $L_{10000}$ colourings:\n  decide +kernel / Euclid rows\n• Leg99 (47 parts) &\n  no-ext Pair154 (919 parts):\n  pure-RUP refutation",
        "#F0FDF4", GREEN, "#14532D")

    box(77.8, 10.6, 21.4, 23.4, "4. Pure-Kernel Audit &\nPalomar Interface",
        "• 17 compared decls.\n  (11 main, 1 witness, 5 lem.)\n• 0 sorry, 0 native_decide\n• 44 Sanity tests\n• 26,919 axiom queries\n• Standard axioms only",
        "#F5F3FF", PURPLE, "#4C1D95")

    for x0, x1 in [(23.0, 25.8), (48.6, 51.0), (74.8, 77.4)]:
        arr = FancyArrowPatch((x0, 22.3), (x1, 22.3), arrowstyle="-|>,head_length=5,head_width=3.2",
                              color=SLATE, lw=1.4)
        ax.add_patch(arr)

    foot = FancyBboxPatch((0.8, 1.2), 98.4, 6.8, boxstyle="round,pad=0.35,rounding_size=0.8",
                          facecolor="#F8FAFC", edgecolor=BORDER, linewidth=0.9)
    ax.add_patch(foot)
    ax.text(50.0, 4.6,
            "Self-contained Lean 4 + Mathlib package (1,128 hashed source files)  •  Challenge.lean / Solution.lean comparator interface\n"
            "All 11 main theorems, 1 closed 5-cycle witness, and 5 supporting lemmas verified under [propext, Classical.choice, Quot.sound]",
            fontsize=6.5, color=SLATE, ha="center", va="center", linespacing=1.45)

    fig.savefig(OUT_DIR / "discovery_architecture.png", dpi=300, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)


def make_obstruction_and_cycle():
    """Figure 3: 11-vertex 4-chromatic P[S] forcing graph + L_39 -> L_40 5-cycle."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.8, 3.85), dpi=300,
                                   gridspec_kw={"width_ratios": [1.06, 1.04], "wspace": 0.14})

    # === Left Panel: P[S] 11-vertex, 20-edge forcing graph ===
    ax1.set_xlim(-1.0, 11.0)
    ax1.set_ylim(-0.6, 11.4)
    ax1.axis("off")
    ax1.set_title("(a) Vertex-critical $P[S]$ ($|V|=11$, $|E|=20$, $\\chi=4$)",
                  fontsize=8.6, fontweight="bold", color=NAVY, pad=6)

    pos = {
        65: (5.0, 9.6),
        25: (2.0, 8.3),
        16: (8.0, 8.3),
        20: (1.0, 5.9),
        60: (4.1, 6.2),
        63: (7.1, 6.2),
        48: (1.9, 3.6),
        36: (5.0, 3.6),
        105: (8.6, 3.6),
        80: (2.5, 1.5),
        84: (7.5, 1.5),
    }
    forced = {
        60: ("A", BLUE, "seed"),
        63: ("B", ORANGE, "seed"),
        65: ("C", TEAL, "seed"),
        16: ("A", BLUE, "1"),
        25: ("B", ORANGE, "2"),
        20: ("C", TEAL, "3"),
        48: ("B", ORANGE, "4"),
        80: ("C", RED, "5"),
        36: ("C", TEAL, "6"),
        105: ("A", BLUE, "7"),
        84: ("C", RED, "8"),
    }
    s_edges = [
        (60, 63), (60, 65), (63, 65), (16, 63), (16, 65), (25, 60), (25, 65),
        (16, 20), (20, 25), (20, 48), (48, 80), (60, 80), (36, 48), (36, 60),
        (36, 105), (63, 105), (63, 84), (84, 105), (80, 84), (48, 60),
    ]
    for u, v in s_edges:
        x1, y1 = pos[u]
        x2, y2 = pos[v]
        pair = {u, v}
        if pair == {80, 84}:
            ax1.plot([x1, x2], [y1, y2], color=RED, lw=2.3, ls="-", zorder=2)
            ax1.text(5.0, 0.25, "conflict: $c(80) = c(84) = C$  (z = 116 > 105)", fontsize=6.6,
                     color=RED, fontweight="bold", ha="center", va="center",
                     bbox=dict(boxstyle="round,pad=0.22", fc="#FFF5F5", ec=RED, lw=0.8))
        elif pair == {36, 105}:
            ax1.plot([x1, x2], [y1, y2], color=PURPLE, lw=1.5, ls="--", zorder=2)
            ax1.text(6.72, 3.98, "z = 111 > 105", fontsize=5.3, color=PURPLE, fontweight="bold", ha="center",
                     va="center", zorder=6,
                     bbox=dict(boxstyle="round,pad=0.12", fc="white", ec="none", alpha=0.92))
        elif pair == {60, 63}:
            ax1.plot([x1, x2], [y1, y2], color="#64748B", lw=1.25, ls="-.", zorder=2)
            ax1.text(5.78, 5.45, "non-critical\nedge", fontsize=5.3, color=SLATE, ha="center",
                     va="center", linespacing=1.0, zorder=6,
                     bbox=dict(boxstyle="round,pad=0.12", fc="white", ec="none", alpha=0.92))
        elif pair == {16, 20}:
            t = np.linspace(0, 1, 40)
            cx, cy = 4.6, 7.6
            bx = (1 - t)**2 * x1 + 2 * (1 - t) * t * cx + t**2 * x2
            by = (1 - t)**2 * y1 + 2 * (1 - t) * t * cy + t**2 * y2
            ax1.plot(bx, by, color="#94A3B8", lw=0.95, zorder=1)
        elif pair == {60, 80}:
            t = np.linspace(0, 1, 40)
            cx, cy = 3.0, 3.8
            bx = (1 - t)**2 * x1 + 2 * (1 - t) * t * cx + t**2 * x2
            by = (1 - t)**2 * y1 + 2 * (1 - t) * t * cy + t**2 * y2
            ax1.plot(bx, by, color="#94A3B8", lw=0.95, zorder=1)
        elif pair == {63, 84}:
            t = np.linspace(0, 1, 40)
            cx, cy = 7.7, 3.8
            bx = (1 - t)**2 * x1 + 2 * (1 - t) * t * cx + t**2 * x2
            by = (1 - t)**2 * y1 + 2 * (1 - t) * t * cy + t**2 * y2
            ax1.plot(bx, by, color="#94A3B8", lw=0.95, zorder=1)
        else:
            ax1.plot([x1, x2], [y1, y2], color="#94A3B8", lw=1.0, zorder=1)

    badge_offsets = {
        65: (0.0, 0.85),
        25: (-0.1, 0.85),
        16: (0.1, 0.85),
        20: (-0.42, -0.88),
        60: (-0.90, -0.60),
        63: (0.95, -0.60),
        48: (-1.35, 0.0),
        36: (0.0, -0.82),
        105: (1.35, 0.0),
        80: (-1.35, 0.0),
        84: (1.35, 0.0),
    }
    for v, (x, y) in pos.items():
        col_lbl, col_hex, step = forced[v]
        ax1.scatter([x], [y], s=400, color=col_hex, edgecolor="white", lw=1.3, zorder=4)
        ax1.text(x, y, f"{v}", color="white", fontsize=7.2, fontweight="bold", ha="center", va="center", zorder=5)
        dx, dy = badge_offsets[v]
        tag = f"{col_lbl}" if step == "seed" else f"{col_lbl} (#{step})"
        ax1.text(x + dx, y + dy, tag, fontsize=6.3, fontweight="bold", color=col_hex,
                 ha="center", va="center", zorder=6)

    ax1.text(5.0, 11.1, "Seed $\\triangle$: 60(A), 63(B), 65(C)  |  Steps #1–#8 force 80 = 84 = C",
             fontsize=6.5, color=SLATE, ha="center", va="center")

    # === Right Panel: L_39 forest + two edges at 40 closing C_5 ===
    ax2.set_xlim(-0.3, 10.7)
    ax2.set_ylim(-0.6, 11.4)
    ax2.axis("off")
    ax2.set_title("(b) Forest $L_{39}$ (17 edges) $\\to$ 5-cycle in $L_{40}$",
                  fontsize=8.6, fontweight="bold", color="#134E4A", pad=6)

    c5_box = FancyBboxPatch((0.0, 4.4), 10.4, 6.5, boxstyle="round,pad=0.25,rounding_size=0.6",
                            facecolor="#F0FAF8", edgecolor=TEAL, lw=0.95)
    ax2.add_patch(c5_box)
    ax2.text(5.2, 10.45, "Active component: 6-vertex tree + 40 $\\Rightarrow$ $C_5$",
             fontsize=6.5, fontweight="bold", color="#134E4A", ha="center", va="center")

    l_pos = {
        5: (3.2, 9.4),
        35: (7.5, 9.4),
        12: (5.3, 8.3),
        9: (2.5, 7.6),
        16: (7.9, 7.3),
        30: (6.7, 5.2),
        40: (3.3, 5.2),
    }
    col1_set = {4, 8, 12, 20, 24, 28, 30, 36}
    l_tree_edges = [(5, 12, "13"), (12, 35, "37"), (9, 12, "15"), (12, 16, "20"), (16, 30, "34")]
    l_new_edges = [(30, 40, "50"), (40, 9, "41")]

    label_pos = {
        (5, 12): (4.55, 9.15),
        (12, 35): (6.45, 9.20),
        (9, 12): (3.75, 8.22),
        (12, 16): (6.75, 8.15),
        (16, 30): (8.05, 6.15),
    }
    for u, v, h in l_tree_edges:
        x1, y1 = l_pos[u]
        x2, y2 = l_pos[v]
        ax2.plot([x1, x2], [y1, y2], color=TEAL, lw=1.4, zorder=2)
        lx, ly = label_pos[(u, v)]
        ax2.text(lx, ly, f"h={h}", fontsize=6.1, color="#134E4A", ha="center", va="center")

    for u, v, h in l_new_edges:
        x1, y1 = l_pos[u]
        x2, y2 = l_pos[v]
        ax2.plot([x1, x2], [y1, y2], color=RED, lw=2.0, ls="--", zorder=2)
        if {u, v} == {30, 40}:
            ax2.text(5.0, 4.72, "h = 50 > 40", fontsize=6.3, fontweight="bold", color=RED, ha="center", va="center")
        else:
            ax2.text(1.70, 6.25, "h = 41 > 40", fontsize=6.3, fontweight="bold", color=RED, ha="center", va="center")

    for v, (x, y) in l_pos.items():
        c = RED if v == 40 else (ORANGE if v in col1_set else BLUE)
        ax2.scatter([x], [y], s=320 if v != 40 else 370, color=c, edgecolor="white", lw=1.1, zorder=4)
        ax2.text(x, y, str(v), color="white", fontsize=7.0, fontweight="bold", ha="center", va="center", zorder=5)

    # Bottom half: other 3 trees of L_39
    other_box = FancyBboxPatch((0.0, -0.35), 10.4, 4.35, boxstyle="round,pad=0.25,rounding_size=0.6",
                               facecolor="#F8FAFC", edgecolor=BORDER, lw=0.95)
    ax2.add_patch(other_box)
    ax2.text(5.2, 3.60, "Remaining 3 trees of $L_{39}$ (bipartite) + 18 isolated vertices",
             fontsize=6.6, fontweight="bold", color=SLATE, ha="center", va="center")

    t_pos = {
        3: (0.85, 2.65), 4: (0.85, 1.35),
        6: (2.25, 2.75), 8: (3.25, 2.75), 15: (4.30, 2.25),
        20: (5.40, 2.75), 21: (6.35, 2.75), 28: (7.30, 2.75),
        36: (5.40, 1.35), 27: (6.45, 1.35),
        24: (9.10, 2.05), 7: (8.35, 2.90), 10: (9.85, 2.90),
        18: (8.35, 1.20), 32: (9.85, 1.20),
    }
    t_edges = [
        (3, 4), (6, 8), (8, 15), (15, 20), (20, 21), (21, 28), (15, 36), (36, 27),
        (24, 7), (24, 10), (24, 18), (24, 32),
    ]
    for u, v in t_edges:
        ax2.plot([t_pos[u][0], t_pos[v][0]], [t_pos[u][1], t_pos[v][1]], color="#718096", lw=1.0, zorder=2)
    for v, (x, y) in t_pos.items():
        c = ORANGE if v in col1_set else BLUE
        ax2.scatter([x], [y], s=175, color=c, edgecolor="white", lw=0.75, zorder=4)
        ax2.text(x, y, str(v), color="white", fontsize=5.8, fontweight="bold", ha="center", va="center", zorder=5)

    ax2.text(5.2, 0.25, "Blue = col 0,  Orange = col 1 ($L_{39}$ 2-colouring),  Red = vertex 40 (3rd colour)",
             fontsize=5.5, color=SLATE, ha="center", va="center")

    fig.savefig(OUT_DIR / "obstruction_and_cycle.png", dpi=300, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)


def make_growth_and_cores():
    """Figure 4: Edge growth + capped contrast + degree distributions of K_154 and K_99."""
    Nmax = 1080
    p_edges, l_edges = build_edges(Nmax)

    p_by_max = np.zeros(Nmax + 1, dtype=int)
    l_by_max = np.zeros(Nmax + 1, dtype=int)
    p_cap_by_max = np.zeros(Nmax + 1, dtype=int)
    l_cap_by_max = np.zeros(Nmax + 1, dtype=int)

    for x, y in p_edges:
        p_by_max[y] += 1
        s = x * x + y * y
        r = math.isqrt(s)
        if is_sq(y * y - x * x):
            p_cap_by_max[y] += 1
        elif r * r == s and r <= Nmax:
            p_cap_by_max[r] += 1

    for x, y in l_edges:
        l_by_max[y] += 1
        r = math.isqrt(x * x + y * y)
        if r <= Nmax:
            l_cap_by_max[r] += 1

    ns = np.arange(1, Nmax + 1)
    p_cum = np.cumsum(p_by_max)[1:]
    l_cum = np.cumsum(l_by_max)[1:]
    p_cap_cum = np.cumsum(p_cap_by_max)[1:]
    l_cap_cum = np.cumsum(l_cap_by_max)[1:]

    k154_set = set(K154)
    adj154 = defaultdict(int)
    for x, y in p_edges:
        if x in k154_set and y in k154_set:
            adj154[x] += 1
            adj154[y] += 1
    deg154 = [adj154[v] for v in K154]

    k99_set = set(K99)
    adj99 = defaultdict(int)
    for x, y in l_edges:
        if x in k99_set and y in k99_set:
            adj99[x] += 1
            adj99[y] += 1
    deg99 = [adj99[v] for v in K99]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.6, 2.75), dpi=300,
                                   gridspec_kw={"width_ratios": [1.14, 1.0], "wspace": 0.25})

    ax1.plot(ns, p_cum, color=BLUE, lw=1.7, label="$|E(P_N)|$ (unrestricted $z$)")
    ax1.plot(ns, p_cap_cum, color=BLUE, lw=1.1, ls="--", alpha=0.65, label="$|E(P_N^{\\mathrm{cap}})|$ ($z \\leq N$)")
    ax1.plot(ns, l_cum, color=TEAL, lw=1.7, label="$|E(L_N)|$ (unrestricted $z$)")
    ax1.plot(ns, l_cap_cum, color=TEAL, lw=1.1, ls="--", alpha=0.65, label="$|E(L_N^{\\mathrm{cap}})|$ ($z \\leq N$)")

    markers = [
        (105, "$N_3{=}105$", BLUE, 1050, 2150, "left", 14),
        (240, "1st $L$-$\\triangle$\n(240)", SLATE, 1450, 2150, "left", 16),
        (510, "$N_4{=}510$", BLUE, 2120, 2450, "right", -18),
        (600, "1st $P$-$K_4$\n(600)", PURPLE, 2780, 3480, "left", 18),
        (1080, "$M_3{=}1080$", TEAL, 1480, 3480, "right", -18),
    ]
    for xval, lbl, col, ytxt, ytop, ha, dx in markers:
        ax1.plot([xval, xval], [0, ytop], color=col, lw=0.85, ls=":", alpha=0.75)
        ax1.text(xval + dx, ytxt, lbl, fontsize=6.2, color=col, fontweight="bold", ha=ha, va="center",
                 bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.95))

    ax1.set_xlim(0, 1110)
    ax1.set_ylim(0, 3600)
    ax1.set_xlabel("Interval endpoint $N$", fontsize=8.0)
    ax1.set_ylabel("Number of edges $|E|$", fontsize=8.0)
    ax1.set_title("(a) Edge growth, capping gap, and milestones", fontsize=8.4, fontweight="bold", color=NAVY)
    ax1.tick_params(labelsize=7.2)
    ax1.grid(True, alpha=0.22, lw=0.6)
    ax1.legend(loc="upper left", fontsize=6.1, frameon=True, framealpha=0.96, edgecolor=BORDER)

    degs = np.arange(3, 23)
    c154 = np.array([deg154.count(int(d)) for d in degs])
    c99 = np.array([deg99.count(int(d)) for d in degs])
    ax2.bar(degs - 0.20, c154, width=0.38, color=BLUE, alpha=0.82, edgecolor="white", lw=0.45,
            label="$P[K_{154}]$ ($\\chi=5$, $\\bar{d}\\approx 8.55$)")
    ax2.bar(degs + 0.20, c99, width=0.38, color=TEAL, alpha=0.88, edgecolor="white", lw=0.45,
            label="$L[K_{99}]$ ($\\chi=4$, $\\bar{d}\\approx 4.75$)")
    ax2.axvline(np.mean(deg154), color=NAVY, lw=1.2, ls="--")
    ax2.axvline(np.mean(deg99), color="#134E4A", lw=1.2, ls="--")
    ax2.annotate(f"mean\n{np.mean(deg99):.2f}", xy=(np.mean(deg99), 34.5), xytext=(5.65, 34.5),
                 fontsize=6.2, color="#134E4A", fontweight="bold", ha="left", va="center",
                 arrowprops=dict(arrowstyle="->", color="#134E4A", lw=0.85))
    ax2.annotate(f"mean {np.mean(deg154):.2f}", xy=(np.mean(deg154), 21.0), xytext=(12.6, 22.8),
                 fontsize=6.4, color=NAVY, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.85))

    ax2.set_xlim(2.2, 23.0)
    ax2.set_ylim(0, 40)
    ax2.set_xlabel("Vertex degree inside induced core", fontsize=8.0)
    ax2.set_ylabel("Number of core vertices", fontsize=8.0)
    ax2.set_title("(b) Degree distributions of refuted cores", fontsize=8.4, fontweight="bold", color=NAVY)
    ax2.tick_params(labelsize=7.2)
    ax2.grid(True, alpha=0.22, lw=0.6)
    ax2.legend(loc="upper right", fontsize=6.3, frameon=True, framealpha=0.95, edgecolor=BORDER)

    fig.savefig(OUT_DIR / "growth_and_cores.png", dpi=300, bbox_inches="tight", pad_inches=0.05)
    plt.close(fig)


if __name__ == "__main__":
    make_hero()
    make_architecture()
    make_obstruction_and_cycle()
    make_growth_and_cores()
    print("Regenerated all 4 figures cleanly.")
