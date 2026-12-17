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

private theorem sq_mod16_eq (n : ℕ) : (n ^ 2) % 16 = ((n % 16) ^ 2) % 16 := by
  rw [Nat.pow_two, Nat.pow_two, Nat.mul_mod]

private theorem sq_mod16_cases :
    ∀ r : Fin 16, r.val ^ 2 % 16 = 0 ∨ r.val ^ 2 % 16 = 1 ∨
      r.val ^ 2 % 16 = 4 ∨ r.val ^ 2 % 16 = 9 := by
  decide

private theorem nondiv4_sq_mod16 :
    ∀ r : Fin 16, r.val % 4 ≠ 0 →
      (r.val ^ 2 % 16 = 1 ∨ r.val ^ 2 % 16 = 9) ∨ r.val ^ 2 % 16 = 4 := by
  decide

private theorem four_dvd_of_sq_mod16_zero :
    ∀ r : Fin 16, r.val ^ 2 % 16 = 0 → r.val % 4 = 0 := by
  decide

private theorem sqrt_sq_eq_of_eq {n t : ℕ} (ht : t ^ 2 = n) : n.sqrt ^ 2 = n := by
  have hle : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
  have hlt : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
  have htt : t * t = n := by simpa [Nat.pow_two] using ht
  have heq : n.sqrt = t := by
    by_cases h1 : n.sqrt < t
    · have hmul : (n.sqrt + 1) * (n.sqrt + 1) ≤ t * t :=
        Nat.mul_le_mul (Nat.succ_le_of_lt h1) (Nat.succ_le_of_lt h1)
      omega
    · by_cases h2 : t < n.sqrt
      · have hmul : (t + 1) * (t + 1) ≤ n.sqrt * n.sqrt :=
          Nat.mul_le_mul (Nat.succ_le_of_lt h2) (Nat.succ_le_of_lt h2)
        have hgt : t * t < (t + 1) * (t + 1) := by
          have h1' : t * t ≤ t * (t + 1) := Nat.mul_le_mul_left t (Nat.le_succ t)
          have h2' : t * (t + 1) < (t + 1) * (t + 1) := by
            rw [Nat.add_mul t 1 (t + 1), Nat.one_mul]
            omega
          exact Nat.lt_of_le_of_lt h1' h2'
        omega
      · omega
  rw [heq, ht]

/-- Every leg-pair edge `{x, y}` has at least one endpoint divisible by `4`:
equivalently, `{n ∈ ℕ_{>0} | ¬ (4 ∣ n)}` is an independent set in the leg-pair graph. -/
theorem legEdge_div_four_or (x y : ℕ) (h : legEdge x y = true) :
    4 ∣ x ∨ 4 ∣ y := by
  simp only [legEdge, square, Bool.and_eq_true, decide_eq_true_eq] at h
  have hz : (x ^ 2 + y ^ 2).sqrt ^ 2 = x ^ 2 + y ^ 2 := h.2
  set z := (x ^ 2 + y ^ 2).sqrt
  have hsum : (x ^ 2 % 16 + y ^ 2 % 16) % 16 = z ^ 2 % 16 := by
    rw [← Nat.add_mod, ← hz]
  have hzc : z ^ 2 % 16 = 0 ∨ z ^ 2 % 16 = 1 ∨ z ^ 2 % 16 = 4 ∨ z ^ 2 % 16 = 9 := by
    rw [sq_mod16_eq z]
    exact sq_mod16_cases ⟨z % 16, Nat.mod_lt z (by decide)⟩
  by_contra hnot
  have hnx : x % 4 ≠ 0 := fun hx0 => hnot (Or.inl (Nat.dvd_of_mod_eq_zero hx0))
  have hny : y % 4 ≠ 0 := fun hy0 => hnot (Or.inr (Nat.dvd_of_mod_eq_zero hy0))
  have hxc : (x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 9) ∨ x ^ 2 % 16 = 4 := by
    rw [sq_mod16_eq x]
    exact nondiv4_sq_mod16 ⟨x % 16, Nat.mod_lt x (by decide)⟩ (by dsimp; omega)
  have hyc : (y ^ 2 % 16 = 1 ∨ y ^ 2 % 16 = 9) ∨ y ^ 2 % 16 = 4 := by
    rw [sq_mod16_eq y]
    exact nondiv4_sq_mod16 ⟨y % 16, Nat.mod_lt y (by decide)⟩ (by dsimp; omega)
  rcases hxc with (hx1 | hx9) | hx4 <;> rcases hyc with (hy1 | hy9) | hy4 <;> omega

private theorem four_mul_sq (a : ℕ) : (4 * a) ^ 2 = 16 * a ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two]
  calc
    4 * a * (4 * a) = 4 * (a * (4 * a)) := Nat.mul_assoc 4 a (4 * a)
    _ = 4 * (4 * (a * a)) := by rw [Nat.mul_left_comm a 4 a]
    _ = 16 * (a * a) := by rw [← Nat.mul_assoc 4 4 (a * a)]

private theorem legEdge_div_four_scale {u v : ℕ} (h : legEdge (4 * u) (4 * v) = true) :
    legEdge u v = true := by
  simp only [legEdge, square, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  set z := ((4 * u) ^ 2 + (4 * v) ^ 2).sqrt
  have hz : z ^ 2 = (4 * u) ^ 2 + (4 * v) ^ 2 := h.2
  have h16 : (4 * u) ^ 2 + (4 * v) ^ 2 = 16 * (u ^ 2 + v ^ 2) := by
    rw [four_mul_sq u, four_mul_sq v, ← Nat.mul_add]
  have hz16 : z ^ 2 = 16 * (u ^ 2 + v ^ 2) := hz.trans h16
  have hzmod0 : (z % 16) ^ 2 % 16 = 0 := by
    rw [← sq_mod16_eq z, hz16, Nat.mul_mod_right]
  have hz4 : (z % 16) % 4 = 0 :=
    four_dvd_of_sq_mod16_zero ⟨z % 16, Nat.mod_lt z (by decide)⟩ hzmod0
  have hzdiv : z = 4 * (z / 4) := by omega
  set t := z / 4
  have ht16 : 16 * t ^ 2 = 16 * (u ^ 2 + v ^ 2) := by
    have h4t : z ^ 2 = 16 * t ^ 2 := by
      rw [hzdiv, four_mul_sq t]
    exact h4t.symm.trans hz16
  have ht : t ^ 2 = u ^ 2 + v ^ 2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) ht16
  exact sqrt_sq_eq_of_eq ht

private theorem mem_page_div_four {M x : ℕ} (hx : x ∈ page (4 * M + 3)) (h4 : 4 ∣ x) :
    x / 4 ∈ page M := by
  have hmod : x % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  have hbounds := Finset.mem_Icc.mp hx
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Lifting a proper `k`-colouring of `L_M` to a proper `(k + 1)`-colouring of `L_{4M+3}`:
multiples of `4` inherit the colour of `n / 4`, and non-multiples of `4` receive the fresh colour `k`. -/
theorem leg_colourable_lift_four (k M : ℕ) (h : Colourable legEdge (page M) k) :
    Colourable legEdge (page (4 * M + 3)) (k + 1) := by
  obtain ⟨c, hproper⟩ := h
  refine ⟨fun x =>
    if hx4 : 4 ∣ x.val then
      let cx := c ⟨x.val / 4, mem_page_div_four x.property hx4⟩
      ⟨cx.val, Nat.lt_trans cx.isLt (Nat.lt_succ_self k)⟩
    else
      ⟨k, Nat.lt_succ_self k⟩, ?_⟩
  intro x y hedge hsame
  rcases legEdge_div_four_or x.val y.val hedge with hx4 | hy4
  · by_cases hy4' : 4 ∣ y.val
    · simp only [dite_eq_left hx4, dite_eq_left hy4'] at hsame
      have hval : (c ⟨x.val / 4, mem_page_div_four x.property hx4⟩).val =
          (c ⟨y.val / 4, mem_page_div_four y.property hy4'⟩).val :=
        congrArg (Fin.val : Fin (k + 1) → ℕ) hsame
      have hxm : x.val = 4 * (x.val / 4) := by have := Nat.mod_eq_zero_of_dvd hx4; omega
      have hym : y.val = 4 * (y.val / 4) := by have := Nat.mod_eq_zero_of_dvd hy4'; omega
      have hedge' : legEdge (x.val / 4) (y.val / 4) = true := by
        apply legEdge_div_four_scale
        rwa [← hxm, ← hym]
      exact hproper ⟨x.val / 4, mem_page_div_four x.property hx4⟩
        ⟨y.val / 4, mem_page_div_four y.property hy4'⟩ hedge' (Fin.ext hval)
    · simp only [dite_eq_left hx4, dite_eq_right hy4'] at hsame
      have hval : (c ⟨x.val / 4, mem_page_div_four x.property hx4⟩).val = k := congrArg Fin.val hsame
      have hlt := (c ⟨x.val / 4, mem_page_div_four x.property hx4⟩).isLt
      omega
  · by_cases hx4' : 4 ∣ x.val
    · simp only [dite_eq_left hx4', dite_eq_left hy4] at hsame
      have hval : (c ⟨x.val / 4, mem_page_div_four x.property hx4'⟩).val =
          (c ⟨y.val / 4, mem_page_div_four y.property hy4⟩).val :=
        congrArg (Fin.val : Fin (k + 1) → ℕ) hsame
      have hxm : x.val = 4 * (x.val / 4) := by have := Nat.mod_eq_zero_of_dvd hx4'; omega
      have hym : y.val = 4 * (y.val / 4) := by have := Nat.mod_eq_zero_of_dvd hy4; omega
      have hedge' : legEdge (x.val / 4) (y.val / 4) = true := by
        apply legEdge_div_four_scale
        rwa [← hxm, ← hym]
      exact hproper ⟨x.val / 4, mem_page_div_four x.property hx4'⟩
        ⟨y.val / 4, mem_page_div_four y.property hy4⟩ hedge' (Fin.ext hval)
    · simp only [dite_eq_right hx4', dite_eq_left hy4] at hsame
      have hval : k = (c ⟨y.val / 4, mem_page_div_four y.property hy4⟩).val := congrArg Fin.val hsame
      have hlt := (c ⟨y.val / 4, mem_page_div_four y.property hy4⟩).isLt
      omega

/-- Page monotonicity of proper `k`-colourability. -/
theorem colourable_page_mono (edge : ℕ → ℕ → Bool) (k m n : ℕ)
    (h : Colourable edge (page n) k) (hmn : m ≤ n) :
    Colourable edge (page m) k :=
  h.restrict (fun _ hx =>
    let ⟨hx1, hxm⟩ := Finset.mem_Icc.mp hx
    Finset.mem_Icc.mpr ⟨hx1, Nat.le_trans hxm hmn⟩)

/-- Exact boundary characterization of a positive threshold `n + 1`:
`Threshold edge k (n + 1)` holds iff `page n` is `k`-colourable and `page (n + 1)` is not. -/
theorem threshold_succ_iff (edge : ℕ → ℕ → Bool) (k n : ℕ) :
    Threshold edge k (n + 1) ↔
      Colourable edge (page n) k ∧ ¬ Colourable edge (page (n + 1)) k :=
  ⟨fun h => ⟨h.1 n (Nat.lt_succ_self n), h.2⟩,
   fun ⟨hlo, hhi⟩ => threshold_of_boundary hlo hhi⟩

/-- Exponential leg-pair threshold scaling `M_{k+1} ≥ 4 M_k`. -/
theorem leg_threshold_scaling_four (k a b : ℕ)
    (ha : Threshold legEdge k a) (hb : Threshold legEdge (k + 1) b) :
    4 * a ≤ b := by
  cases a with
  | zero => exact Nat.zero_le b
  | succ m =>
    have hcol_m : Colourable legEdge (page m) k := ha.1 m (Nat.lt_succ_self m)
    have hcol_lift : Colourable legEdge (page (4 * m + 3)) (k + 1) :=
      leg_colourable_lift_four k m hcol_m
    by_contra hlt
    have hle : b ≤ 4 * m + 3 := by omega
    exact hb.2 (colourable_page_mono legEdge (k + 1) b (4 * m + 3) hcol_lift hle)

end PythagoreanPairColouringThresholds
