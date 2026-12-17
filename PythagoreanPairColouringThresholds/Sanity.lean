/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds

public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds.Sanity

theorem page_endpoints : 1 ∈ page 5 ∧ 5 ∈ page 5 ∧ 0 ∉ page 5 := by decide +kernel
theorem unrestricted_hypotenuse : legEdge 36 105 = true ∧ legEdge 80 84 = true := by decide +kernel
theorem hypotenuse_pair : pairEdge 3 5 = true ∧ pairEdge 5 3 = true := by decide +kernel
theorem hypotenuse_is_not_a_leg : legEdge 3 5 ≠ true := by decide +kernel
theorem no_spurious_edges : pairEdge 0 1 ≠ true ∧ pairEdge 3 3 ≠ true ∧
    pairEdge 1 2 ≠ true := by decide +kernel
theorem nonempty_graph_witness : ∃ x ∈ page 5, ∃ y ∈ page 5, legEdge x y = true :=
  ⟨3, by decide +kernel, 4, by decide +kernel, by decide +kernel⟩
theorem unordered_triangle : edgeCount pairEdge {3, 4, 5} = 3 := by decide +kernel
theorem core_sizes : pairCore.card = 154 ∧ legCore.card = 99 := by decide +kernel

theorem leg_triple : legStep 3 4 5 := by unfold legStep; decide +kernel
theorem wrong_hypotenuse : ¬ legStep 3 4 6 := by unfold legStep; decide +kernel
theorem square_yes : square 25 = true := by decide +kernel
theorem nonsquare : square 24 ≠ true := by decide +kernel
theorem before_page : 0 ∉ page 5 := by decide +kernel
theorem pair_core_member : 32 ∈ pairCore := by decide +kernel
theorem outside_pair_core : 0 ∉ pairCore := by decide +kernel
theorem outside_leg_core : 0 ∉ legCore := by decide +kernel
theorem obstruction_member : 16 ∈ obstruction := by decide +kernel
theorem outside_obstruction : 1 ∉ obstruction := by decide +kernel
theorem triangle_count_not_doubled : edgeCount pairEdge {3,4,5} ≠ 6 := by decide +kernel

theorem empty_edges_colourable (n : ℕ) : Colourable (fun _ _ => false) (page n) 1 :=
  ⟨fun _ => 0, fun _ _ h => by contradiction⟩

theorem loop_forbids_colour : ¬ Colourable (fun _ _ => true) (page 1) 1 := by
  rintro ⟨f,proper⟩
  let x : {i // i ∈ page 1} := ⟨1,by decide +kernel⟩
  exact proper x x rfl rfl

theorem loop_threshold : Threshold (fun _ _ => true) 1 1 := by
  refine ⟨?_,loop_forbids_colour⟩
  intro n h
  have : n = 0 := by omega
  subst n
  refine ⟨fun _ => 0,?_⟩
  intro x
  have hx := x.property
  simp [page] at hx

theorem no_edgeless_threshold : ¬ Threshold (fun _ _ => false) 1 1 :=
  fun h => h.2 (empty_edges_colourable 1)

/-! ## One-colour thresholds and four colours on leg pairs through 10000 -/

/-- Hypothesis-satisfiability witness for `leg_four_up_to_10000`: its range hypothesis holds at `m = 10000`. -/
theorem leg_four_up_to_10000_nonvacuous : ∃ m : ℕ, ∃ _ : m ≤ 10000, True :=
  ⟨10000, Nat.le_refl 10000, trivial⟩

theorem page_three_edgeless : ∀ x ∈ page 3, ∀ y ∈ page 3,
    pairEdge x y = false ∧ legEdge x y = false := by decide +kernel

theorem first_edge : pairEdge 3 4 = true ∧ legEdge 3 4 = true ∧ 4 ∈ page 4 := by
  decide +kernel

theorem one_colour_page_three : Colourable pairEdge (page 3) 1 ∧ Colourable legEdge (page 3) 1 := by
  refine ⟨⟨fun _ => 0, ?_⟩, ⟨fun _ => 0, ?_⟩⟩ <;> intro x y adjacent
  · rw [(page_three_edgeless x.val x.property y.val y.property).1] at adjacent
    exact absurd adjacent (by decide)
  · rw [(page_three_edgeless x.val x.property y.val y.property).2] at adjacent
    exact absurd adjacent (by decide)

theorem one_colour_fails_page_four :
    ¬ Colourable pairEdge (page 4) 1 ∧ ¬ Colourable legEdge (page 4) 1 := by
  have same : ∀ i j : Fin 1, i = j := by decide +kernel
  constructor <;> rintro ⟨colour, proper⟩ <;>
    exact proper ⟨3, by decide +kernel⟩ ⟨4, by decide +kernel⟩ (by decide +kernel) (same _ _)

/-- The one-colour thresholds cannot be moved by one in either direction. -/
theorem one_colour_threshold_mutants :
    ¬ Threshold pairEdge 1 3 ∧ ¬ Threshold pairEdge 1 5 ∧
    ¬ Threshold legEdge 1 3 ∧ ¬ Threshold legEdge 1 5 :=
  ⟨fun h => h.2 one_colour_page_three.1,
   fun h => one_colour_fails_page_four.1 (h.1 4 (by decide)),
   fun h => h.2 one_colour_page_three.2,
   fun h => one_colour_fails_page_four.2 (h.1 4 (by decide))⟩

/-- Weakening four colours to one makes the range statement through 10000 false. -/
theorem one_colour_range_mutant : ¬ ∀ m ≤ 10000, Colourable legEdge (page m) 1 :=
  fun h => one_colour_fails_page_four.2 (h 4 (by decide))

/-- Four colours by residue mod 4 already separate the only leg pair through 5. -/
theorem four_colours_page_five : Colourable legEdge (page 5) 4 := by
  refine ⟨fun x => ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
  intro x y adjacent same
  have table : ∀ a ∈ page 5, ∀ b ∈ page 5, legEdge a b = true → a % 4 ≠ b % 4 := by
    decide +kernel
  exact table x.val x.property y.val y.property adjacent (congrArg Fin.val same)

/-- Without colours a nonempty page is never colourable. -/
theorem zero_colours_fail : ¬ Colourable legEdge (page 1) 0 := by
  rintro ⟨colour, -⟩
  exact (colour ⟨1, by decide +kernel⟩).elim0

/-! ## Mod-4 independent set, lifting, monotonicity, and scaling witnesses -/

/-- Hypothesis-satisfiability witness for `legEdge_div_four_or`. -/
theorem legEdge_div_four_or_nonvacuous :
    ∃ (x : ℕ) (y : ℕ) (_ : legEdge x y = true), True :=
  ⟨3, 4, by decide +kernel, trivial⟩

/-- Hypothesis-satisfiability witness for `leg_colourable_lift_four`. -/
theorem leg_colourable_lift_four_nonvacuous :
    ∃ (k : ℕ) (M : ℕ) (_ : Colourable legEdge (page M) k), True :=
  ⟨1, 3, one_colour_page_three.2, trivial⟩

/-- Hypothesis-satisfiability witness for `colourable_page_mono`. -/
theorem colourable_page_mono_nonvacuous :
    ∃ (edge : ℕ → ℕ → Bool) (k : ℕ) (m : ℕ) (n : ℕ)
      (_ : Colourable edge (page n) k) (_ : m ≤ n), True :=
  ⟨legEdge, 1, 2, 3, one_colour_page_three.2, by decide, trivial⟩

/-- Binder-inhabitation check for `threshold_succ_iff`. -/
theorem threshold_succ_iff_nonvacuous :
    ∃ (edge : ℕ → ℕ → Bool) (k : ℕ) (n : ℕ), True :=
  ⟨pairEdge, 1, 3, trivial⟩

/-- Hypothesis-satisfiability witness for `leg_threshold_scaling_four`. -/
theorem leg_threshold_scaling_four_nonvacuous :
    ∃ (k : ℕ) (a : ℕ) (b : ℕ)
      (_ : Threshold legEdge k a) (_ : Threshold legEdge (k + 1) b), True :=
  ⟨1, 4, 40, leg_one, leg_two, trivial⟩

/-- Concrete instantiation of `legEdge_div_four_or`: `(3, 4)` is a leg edge with `4 ∣ 4`. -/
theorem legEdge_div_four_or_witness :
    ∃ x y : ℕ, legEdge x y = true ∧ (4 ∣ x ∨ 4 ∣ y) :=
  ⟨3, 4, by decide +kernel, Or.inr (Nat.dvd_refl 4)⟩

/-- Hypothesis-satisfiability witness for `leg_colourable_lift_four`: lifting `page 3` (`k = 1`)
produces a proper 2-colouring of `page 15`. -/
theorem leg_colourable_lift_four_witness :
    Colourable legEdge (page 3) 1 ∧ Colourable legEdge (page (4 * 3 + 3)) 2 :=
  ⟨one_colour_page_three.2, leg_colourable_lift_four 1 3 one_colour_page_three.2⟩

/-- Hypothesis-satisfiability witness for `colourable_page_mono`: restricting `page 3` to `page 2`. -/
theorem colourable_page_mono_witness :
    Colourable legEdge (page 3) 1 ∧ 2 ≤ 3 ∧ Colourable legEdge (page 2) 1 :=
  ⟨one_colour_page_three.2, by decide,
   colourable_page_mono legEdge 1 2 3 one_colour_page_three.2 (by decide)⟩

/-- Hypothesis-satisfiability witness for `threshold_succ_iff`: `N_1 = 4 = 3 + 1`. -/
theorem threshold_succ_iff_witness :
    Threshold pairEdge 1 (3 + 1) ∧ Colourable pairEdge (page 3) 1 ∧
    ¬ Colourable pairEdge (page 4) 1 :=
  ⟨pair_one, (threshold_succ_iff pairEdge 1 3).mp pair_one⟩

/-- Hypothesis-satisfiability witness for `leg_threshold_scaling_four`: `M_1 = 4`, `M_2 = 40`,
and `4 * 4 ≤ 40`. -/
theorem leg_threshold_scaling_four_witness :
    Threshold legEdge 1 4 ∧ Threshold legEdge 2 40 ∧ 4 * 4 ≤ 40 :=
  ⟨leg_one, leg_two, leg_threshold_scaling_four 1 4 40 leg_one leg_two⟩

/-- Planted mutant: divisibility by `4` in `legEdge_div_four_or` cannot be strengthened to `8`
(counterexample `x = 3, y = 4`). -/
theorem legEdge_div_eight_mutant : ¬ ∀ x y : ℕ, legEdge x y = true → 8 ∣ x ∨ 8 ∣ y := fun h =>
  (by decide : ¬ (8 ∣ 3 ∨ 8 ∣ 4)) (h 3 4 (by decide +kernel))

/-- Planted mutant: the mod-4 independent-set property is specific to `legEdge` and fails for
`pairEdge` (counterexample `x = 3, y = 5`, where `5` is the hypotenuse). -/
theorem pairEdge_div_four_mutant : ¬ ∀ x y : ℕ, pairEdge x y = true → 4 ∣ x ∨ 4 ∣ y := fun h =>
  (by decide : ¬ (4 ∣ 3 ∨ 4 ∣ 5)) (h 3 5 (by decide +kernel))

end PythagoreanPairColouringThresholds.Sanity
