/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.MaskGraph
public import PythagoreanPairColouringThresholds.Boundary.LegRows
public import PythagoreanPairColouringThresholds.Boundary.LegSquares
public import PythagoreanPairColouringThresholds.Boundary.PairRows
public import PythagoreanPairColouringThresholds.Boundary.PairSquares

public section
set_option autoImplicit false
set_option maxRecDepth 8192

namespace PythagoreanPairColouringThresholds

private theorem leg_row {x : ℕ} (pos : 0 < x) (up : x ≤ 1079) :
    BoundaryMask.contains (LegMask.bank (LegMask.colour x).val) (x*x) = true ∧
    BoundaryMask.separated (x*x) LegMask.squares (LegMask.bank (LegMask.colour x).val) = true := by
  simpa only [LegMask.row, Bool.and_eq_true] using LegMask.allLegRows x pos (by omega)

/-- The published three-colour table covers every leg edge through 1079. -/
theorem leg_below_1080 : Colourable legEdge (page 1079) 3 :=
  MaskColouring.leg (m := 1525) {
    colour := LegMask.colour
    bank := LegMask.bank
    squares := LegMask.squares
    bound := by decide +kernel
    sq_mem := fun z pos up => LegMask.allLegSquares z pos (by omega)
    mem := fun _ pos up => (leg_row pos up).1
    sum_clear := fun _ pos up => (leg_row pos up).2
  }

private theorem pair_row {x : ℕ} (pos : 0 < x) (up : x ≤ 509) :
    (BoundaryMask.contains (PairMask.bank (PairMask.colour x).val) (x*x) = true ∧
     BoundaryMask.separated (x*x) PairMask.squares (PairMask.bank (PairMask.colour x).val) = true) ∧
    BoundaryMask.separated (x*x) (PairMask.bank (PairMask.colour x).val) PairMask.squares = true := by
  simpa only [PairMask.row, Bool.and_eq_true] using PairMask.allPairRows x pos (by omega)

/-- The four-colour table through 509 separates both legs and leg–hypotenuse pairs. -/
theorem pair_below_510 : Colourable pairEdge (page 509) 4 :=
  MaskColouring.pair (m := 719) {
    colour := PairMask.colour
    bank := PairMask.bank
    squares := PairMask.squares
    bound := by decide +kernel
    sq_mem := fun z pos up => PairMask.allPairSquares z pos (by omega)
    mem := fun _ pos up => (pair_row pos up).1.1
    sum_clear := fun _ pos up => (pair_row pos up).1.2
  } (fun _ pos up => (pair_row pos up).2)

end PythagoreanPairColouringThresholds
