/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.Graph
public import PythagoreanPairColouringThresholds.Leg99.Leg99Graph

public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds

/-- A proper colouring on the induced core would colour every square-sum edge
used by the finite refutation. -/
theorem legCore_uncolourable : ¬ Colourable legEdge legCore 3 := by
  rintro ⟨colour, proper⟩
  let extend (x : ℕ) : Fin 3 := if hx : x ∈ legCore then colour ⟨x, hx⟩ else 0
  apply Leg99Certificate.impossibleColouring extend
  intro x hx y hy z hxy squareSum
  have mx : x ∈ legCore := List.mem_toFinset.mpr hx
  have my : y ∈ legCore := List.mem_toFinset.mpr hy
  have positive : 0 ∉ legCore := by decide +kernel
  have px : 0 < x := Nat.pos_of_ne_zero (fun eq => positive (eq ▸ mx))
  have py : 0 < y := Nat.pos_of_ne_zero (fun eq => positive (eq ▸ my))
  have edge : legEdge x y = true := by
    simp [legEdge, square, Nat.pow_two, px, py, ne_of_lt hxy, squareSum, Nat.sqrt_eq]
  simpa [extend, mx, my] using proper ⟨x, mx⟩ ⟨y, my⟩ edge

end PythagoreanPairColouringThresholds
