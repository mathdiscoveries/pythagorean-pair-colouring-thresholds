/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.Colourings
public import PythagoreanPairColouringThresholds.ColourBoundaries

public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds

/-- Transfer a refutation on a list of vertices to the frozen pair graph. -/
theorem pair_core_of_refutation {vertices : List ℕ} (eqCore : vertices.toFinset = pairCore)
    (impossible : ∀ f : ℕ → Fin 4,
      (∀ x ∈ vertices, ∀ y ∈ vertices, ∀ z : ℕ,
        x < y → (x*x + y*y = z*z ∨ y*y = x*x + z*z) → f x ≠ f y) → False) :
    ¬ Colourable pairEdge pairCore 4 := by
  rintro ⟨colour, proper⟩
  let extend (x : ℕ) : Fin 4 := if hx : x ∈ pairCore then colour ⟨x, hx⟩ else 0
  apply impossible extend
  intro x hx y hy z hxy relation
  have mx : x ∈ pairCore := eqCore ▸ List.mem_toFinset.mpr hx
  have my : y ∈ pairCore := eqCore ▸ List.mem_toFinset.mpr hy
  have nonzero : 0 ∉ pairCore := by decide +kernel
  have px : 0 < x := Nat.pos_of_ne_zero (fun eq => nonzero (eq ▸ mx))
  have py : 0 < y := by omega
  have edge : pairEdge x y = true := by
    simp only [pairEdge, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨⟨px, py, ne_of_lt hxy⟩, ?_⟩
    rcases relation with sum | diff
    · left
      simp [square, Nat.pow_two, sum, Nat.sqrt_eq]
    · right
      rw [max_eq_right hxy.le, min_eq_left hxy.le]
      have sub : y*y-x*x = z*z := by omega
      simp [square, Nat.pow_two, sub, Nat.sqrt_eq]
  simpa [extend, mx, my] using proper ⟨x, mx⟩ ⟨y, my⟩ edge

/-- The checked colouring through 509 supplies the lower half of this threshold.
Only a refutation of the colouring on the 154 specified vertices is needed. -/
theorem pair_four_of_core (core : ¬ Colourable pairEdge pairCore 4) :
    Threshold pairEdge 4 510 := by
  apply threshold_of_boundary pair_below_510
  intro colouring
  exact core (colouring.restrict (by decide +kernel))

end PythagoreanPairColouringThresholds
