/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.Colourings
public import PythagoreanPairColouringThresholds.Obstruction
public import PythagoreanPairColouringThresholds.PairBoundary
public import PythagoreanPairColouringThresholds.ColourBoundaries
public import PythagoreanPairColouringThresholds.PairFour
public import PythagoreanPairColouringThresholds.LegCore

public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds

private def colourFour (x : ℕ) : Fin 2 := if x = 4 then 1 else 0

/-- The only edge on the four-point page is 3–4. Adding 5 completes the triangle. -/
theorem pair_two : Threshold pairEdge 2 5 := by
  constructor
  · intro n hn
    refine ⟨fun x => colourFour x.val, ?_⟩
    intro x y hedge
    have table : ∀ i j : Fin 5, pairEdge i.val j.val = true →
        colourFour i.val ≠ colourFour j.val := by decide +kernel
    have hx := (Finset.mem_Icc.mp x.property).2
    have hy := (Finset.mem_Icc.mp y.property).2
    exact table ⟨x.val, lt_of_le_of_lt hx hn⟩ ⟨y.val, lt_of_le_of_lt hy hn⟩ hedge
  · rintro ⟨colour, h⟩
    let a : {x // x ∈ page 5} := ⟨3, by decide +kernel⟩
    let b : {x // x ∈ page 5} := ⟨4, by decide +kernel⟩
    let c : {x // x ∈ page 5} := ⟨5, by decide +kernel⟩
    have triangle : ∀ i j k : Fin 2, i ≠ j → i ≠ k → j ≠ k → False := by decide +kernel
    exact triangle (colour a) (colour b) (colour c) (h a b (by decide +kernel))
      (h a c (by decide +kernel)) (h b c (by decide +kernel))

theorem leg_five_cycle :
    [9, 12, 16, 30, 40].Nodup ∧ (∀ v ∈ [9, 12, 16, 30, 40], v ∈ page 40) ∧
    legStep 9 12 15 ∧ legStep 12 16 20 ∧ legStep 16 30 34 ∧
    legStep 30 40 50 ∧ legStep 40 9 41 := by
  refine ⟨by decide +kernel, ?_, by unfold legStep; decide +kernel⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The five-cycle forbids two colours at 40, after a proper colouring through 39. -/
theorem leg_two : Threshold legEdge 2 40 := by
  apply threshold_of_boundary leg_below_forty
  rintro ⟨c, proper⟩
  let a : {n // n ∈ page 40} := ⟨9, by decide +kernel⟩
  let b : {n // n ∈ page 40} := ⟨12, by decide +kernel⟩
  let d : {n // n ∈ page 40} := ⟨16, by decide +kernel⟩
  let e : {n // n ∈ page 40} := ⟨30, by decide +kernel⟩
  let f : {n // n ∈ page 40} := ⟨40, by decide +kernel⟩
  have two_steps : ∀ i j k : Fin 2, i ≠ j → j ≠ k → i = k := by decide +kernel
  obtain ⟨_, _, ab, bd, de, ef, fa⟩ := leg_five_cycle
  have ad := two_steps (c a) (c b) (c d) (proper a b ab.1) (proper b d bd.1)
  have df := two_steps (c d) (c e) (c f) (proper d e de.1) (proper e f ef.1)
  exact proper f a fa.1 (ad.trans df).symm

/-- The induced eleven-vertex graph has 20 edges and becomes three-colourable
after deletion of any single vertex. -/
theorem obstruction_critical :
    edgeCount pairEdge obstruction = 20 ∧ ¬ Colourable pairEdge obstruction 3 ∧
    ∀ v ∈ obstruction, Colourable pairEdge (obstruction.erase v) 3 :=
  ⟨by decide +kernel, obstruction_uncolourable, obstruction_deletions⟩

theorem pair_three : Threshold pairEdge 3 105 := by
  apply threshold_of_boundary pair_below_105
  intro colouring
  exact obstruction_critical.2.1 (colouring.restrict (by decide +kernel))

theorem leg_core_three : ¬ Colourable legEdge legCore 3 := legCore_uncolourable

/-- The three-colour witness through 1079 and the refuted core on page 1080
determine the first failing leg page. -/
theorem leg_three : Threshold legEdge 3 1080 := by
  apply threshold_of_boundary leg_below_1080
  intro colouring
  exact leg_core_three (colouring.restrict (by decide +kernel))

end PythagoreanPairColouringThresholds
