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

/-- A proper colouring of the triangle 60, 63, 65 determines the colours of eight
more vertices. The adjacent vertices 80 and 84 are forced to agree. -/
theorem obstruction_uncolourable : ¬ Colourable pairEdge obstruction 3 := by
  rintro ⟨colour, proper⟩
  let c (x : ℕ) : Fin 3 := if hx : x ∈ obstruction then colour ⟨x, hx⟩ else 0
  have edge (x y : ℕ) (h : x ∈ obstruction ∧ y ∈ obstruction ∧ pairEdge x y = true) :
      c x ≠ c y := by
    simpa only [c, dite_eq_left h.1, dite_eq_left h.2.1] using
      proper ⟨x, h.1⟩ ⟨y, h.2.1⟩ h.2.2
  have palette : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (∀ d, d ≠ b → d ≠ c → d = a) ∧
      (∀ d, d ≠ a → d ≠ c → d = b) ∧
      (∀ d, d ≠ a → d ≠ b → d = c) := by decide +kernel
  obtain ⟨forceA, forceB, forceC⟩ := palette (c 60) (c 63) (c 65)
    (edge 60 63 (by decide +kernel)) (edge 60 65 (by decide +kernel))
    (edge 63 65 (by decide +kernel))
  have h16 : c 16 = c 60 := forceA (c 16)
    (edge 16 63 (by decide +kernel))
    (edge 16 65 (by decide +kernel))
  have h25 : c 25 = c 63 := forceB (c 25)
    (edge 25 60 (by decide +kernel))
    (edge 25 65 (by decide +kernel))
  have h20 : c 20 = c 65 := forceC (c 20)
    (by simpa only [h16] using edge 20 16 (by decide +kernel))
    (by simpa only [h25] using edge 20 25 (by decide +kernel))
  have h48 : c 48 = c 63 := forceB (c 48)
    (edge 48 60 (by decide +kernel))
    (by simpa only [h20] using edge 48 20 (by decide +kernel))
  have h80 : c 80 = c 65 := forceC (c 80)
    (edge 80 60 (by decide +kernel))
    (by simpa only [h48] using edge 80 48 (by decide +kernel))
  have h36 : c 36 = c 65 := forceC (c 36)
    (edge 36 60 (by decide +kernel))
    (by simpa only [h48] using edge 36 48 (by decide +kernel))
  have h105 : c 105 = c 60 := forceA (c 105)
    (edge 105 63 (by decide +kernel))
    (by simpa only [h36] using edge 105 36 (by decide +kernel))
  have h84 : c 84 = c 65 := forceC (c 84)
    (by simpa only [h105] using edge 84 105 (by decide +kernel))
    (edge 84 63 (by decide +kernel))
  exact edge 80 84 (by decide +kernel) (h80.trans h84.symm)

/-- Rows index the deleted vertex. Columns index the surviving vertices in the same
increasing order. The unused diagonal and all off-set entries may take any colour. -/
private def deletionColour (v x : ℕ) : Fin 3 :=
  let vertices := [16, 20, 25, 36, 48, 60, 63, 65, 80, 84, 105]
  let rows : Array (Array (Fin 3)) := #[
    #[0, 0, 1, 1, 2, 0, 1, 2, 1, 0, 2],
    #[0, 0, 1, 1, 2, 0, 1, 2, 1, 0, 2],
    #[0, 1, 0, 1, 2, 0, 1, 2, 1, 0, 2],
    #[0, 1, 2, 0, 2, 0, 2, 1, 1, 0, 1],
    #[0, 1, 2, 1, 0, 0, 2, 1, 2, 1, 0],
    #[0, 1, 0, 0, 2, 0, 1, 2, 1, 0, 2],
    #[0, 1, 0, 0, 2, 1, 0, 2, 0, 1, 2],
    #[0, 1, 0, 1, 0, 2, 1, 0, 1, 0, 2],
    #[0, 1, 2, 1, 2, 0, 2, 1, 0, 1, 0],
    #[0, 1, 2, 1, 2, 0, 2, 1, 1, 0, 0],
    #[0, 1, 2, 1, 2, 0, 2, 1, 1, 0, 0]]
  ((rows[vertices.idxOf v]?).getD #[])[vertices.idxOf x]?.getD 0

theorem obstruction_deletions (v : ℕ) (hv : v ∈ obstruction) :
    Colourable pairEdge (obstruction.erase v) 3 := by
  have table : ∀ w ∈ obstruction, ∀ x ∈ obstruction.erase w, ∀ y ∈ obstruction.erase w,
      deletionColour w x = deletionColour w y → pairEdge x y = false := by decide +kernel
  exact colourable_of_table (deletionColour v) (table v hv)

end PythagoreanPairColouringThresholds
