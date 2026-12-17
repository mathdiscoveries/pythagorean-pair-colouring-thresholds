/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.Graph

public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds

/-- Restrict a proper colouring to an induced subgraph. -/
theorem Colourable.restrict {edge : ℕ → ℕ → Bool} {s t : Finset ℕ} {k : ℕ}
    (colouring : Colourable edge t k) (sub : s ⊆ t) : Colourable edge s k := by
  obtain ⟨c, proper⟩ := colouring
  let includeVertex (x : {n // n ∈ s}) : {n // n ∈ t} := ⟨x.val, sub x.property⟩
  exact ⟨fun x => c (includeVertex x), fun x y h => proper (includeVertex x) (includeVertex y) h⟩

/-- The two boundary pages determine the least failing page. -/
theorem threshold_of_boundary {edge : ℕ → ℕ → Bool} {k n : ℕ}
    (below : Colourable edge (page n) k) (above : ¬ Colourable edge (page (n + 1)) k) :
    Threshold edge k (n + 1) := by
  refine ⟨fun m hm => below.restrict ?_, above⟩
  intro x hx
  obtain ⟨hx1, hxm⟩ := Finset.mem_Icc.mp hx
  exact Finset.mem_Icc.mpr ⟨hx1, hxm.trans (Nat.le_of_lt_succ hm)⟩

/-- It suffices to test pairs receiving the same colour. -/
theorem colourable_of_table {edge : ℕ → ℕ → Bool} {s : Finset ℕ} {k : ℕ}
    (c : ℕ → Fin k) (table : ∀ x ∈ s, ∀ y ∈ s, c x = c y → edge x y = false) :
    Colourable edge s k := by
  refine ⟨fun x => c x.val, ?_⟩
  intro x y adjacent same
  have incompatible := table x x.property y y.property same
  simp [adjacent] at incompatible

private def legColour (x : ℕ) : Fin 2 :=
  if x ∈ [4, 8, 12, 20, 24, 28, 30, 36] then 1 else 0

theorem leg_below_forty : Colourable legEdge (page 39) 2 :=
  colourable_of_table legColour (by decide +kernel)

end PythagoreanPairColouringThresholds
