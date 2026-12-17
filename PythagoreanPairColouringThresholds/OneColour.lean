/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.Colourings

public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds

/-- A single colour is proper exactly while the page has no edge. -/
private theorem single_colour_blocked {edge : ℕ → ℕ → Bool} {n x y : ℕ}
    (hx : x ∈ page n) (hy : y ∈ page n) (adjacent : edge x y = true) :
    ¬ Colourable edge (page n) 1 := by
  rintro ⟨colour, proper⟩
  have same : ∀ i j : Fin 1, i = j := by decide +kernel
  exact proper ⟨x, hx⟩ ⟨y, hy⟩ adjacent (same _ _)

/-- N_1 = 4: the pages 1..3 carry no Pythagorean pair, and 3, 4 are two
sides of the 3-4-5 triangle. -/
theorem pair_one : Threshold pairEdge 1 4 := by
  apply threshold_of_boundary (n := 3)
  · exact colourable_of_table (fun _ => 0) (by decide +kernel)
  · exact single_colour_blocked (x := 3) (y := 4) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

/-- M_1 = 4: the pages 1..3 carry no leg pair, and 3, 4 are the legs of the
3-4-5 triangle. -/
theorem leg_one : Threshold legEdge 1 4 := by
  apply threshold_of_boundary (n := 3)
  · exact colourable_of_table (fun _ => 0) (by decide +kernel)
  · exact single_colour_blocked (x := 3) (y := 4) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PythagoreanPairColouringThresholds
