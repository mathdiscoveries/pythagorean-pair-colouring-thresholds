/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.Colourings
public import PythagoreanPairColouringThresholds.LegFour.Rows
public import Mathlib.NumberTheory.PythagoreanTriples

public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds

/-! # Four colours on the leg-pair graph through 10000

Every leg pair `x, y` is `K (p^2 - q^2), 2Kpq` in some order, with `0 < q < p`
and `0 < K` (Euclid's parametrisation, `PythagoreanTriple.classification` in
Mathlib). The kernel check `LegFour.allRows` visits every such triple with
both legs at most 10000 and finds different colour codes at the two legs. -/

namespace LegFourProof

/-- The colour stored in `LegFour.colourMask`. -/
def colour (x : ℕ) : Fin 4 := ⟨LegFour.code x, Nat.mod_lt _ (by decide)⟩

/-- An integer Euclid parametrisation of two positive legs becomes a natural one. -/
theorem euclid_nat {u v : ℕ} {k m n : ℤ}
    (hu : (u : ℤ) = k * (m ^ 2 - n ^ 2)) (hv : (v : ℤ) = k * (2 * m * n))
    (pu : 0 < u) (pv : 0 < v) :
    ∃ K p q : ℕ, 0 < K ∧ 0 < q ∧ q < p ∧
      u = K * (p * p - q * q) ∧ v = K * (2 * p * q) := by
  have hv' : v = k.natAbs * (2 * m.natAbs * n.natAbs) := by
    have h := congrArg Int.natAbs hv
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h
    exact h
  have hu' : u = k.natAbs * (m ^ 2 - n ^ 2).natAbs := by
    have h := congrArg Int.natAbs hu
    rw [Int.natAbs_natCast, Int.natAbs_mul] at h
    exact h
  have sq_m : ((m.natAbs * m.natAbs : ℕ) : ℤ) = m ^ 2 := by
    rw [Nat.cast_mul, Int.natAbs_mul_self']
    ring
  have sq_n : ((n.natAbs * n.natAbs : ℕ) : ℤ) = n ^ 2 := by
    rw [Nat.cast_mul, Int.natAbs_mul_self']
    ring
  have kpos : 0 < k.natAbs := Nat.pos_of_ne_zero fun h => by
    simp only [h, Nat.zero_mul] at hv'
    omega
  have mpos : 0 < m.natAbs := Nat.pos_of_ne_zero fun h => by
    simp only [h, Nat.mul_zero, Nat.zero_mul] at hv'
    omega
  have npos : 0 < n.natAbs := Nat.pos_of_ne_zero fun h => by
    simp only [h, Nat.mul_zero, Nat.zero_mul] at hv'
    omega
  rcases lt_trichotomy m.natAbs n.natAbs with lt | eq | gt
  · have le : m.natAbs * m.natAbs ≤ n.natAbs * n.natAbs :=
      Nat.mul_self_le_mul_self lt.le
    have diff : m ^ 2 - n ^ 2 =
        -((n.natAbs * n.natAbs - m.natAbs * m.natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_sub le, sq_m, sq_n]
      ring
    refine ⟨k.natAbs, n.natAbs, m.natAbs, kpos, mpos, lt, ?_, ?_⟩
    · rw [hu', diff, Int.natAbs_neg, Int.natAbs_natCast]
    · rw [hv']
      ring
  · exfalso
    have zero : m ^ 2 - n ^ 2 = 0 := by
      rw [← sq_m, ← sq_n, eq, sub_self]
    rw [zero, mul_zero] at hu
    omega
  · have le : n.natAbs * n.natAbs ≤ m.natAbs * m.natAbs :=
      Nat.mul_self_le_mul_self gt.le
    have diff : m ^ 2 - n ^ 2 =
        ((m.natAbs * m.natAbs - n.natAbs * n.natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_sub le, sq_m, sq_n]
    exact ⟨k.natAbs, m.natAbs, n.natAbs, kpos, npos, gt,
      by rw [hu', diff, Int.natAbs_natCast], hv'⟩

/-- Every leg pair is a multiple of a Euclid pair `(p^2 - q^2, 2pq)`, `0 < q < p`. -/
theorem leg_param {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x * x + y * y = z * z) :
    ∃ K p q : ℕ, 0 < K ∧ 0 < q ∧ q < p ∧
      ((x = K * (p * p - q * q) ∧ y = K * (2 * p * q)) ∨
       (y = K * (p * p - q * q) ∧ x = K * (2 * p * q))) := by
  have triple : PythagoreanTriple (x : ℤ) y z := by
    unfold PythagoreanTriple
    exact_mod_cast h
  obtain ⟨k, m, n, legs, -⟩ := PythagoreanTriple.classification.mp triple
  rcases legs with ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
  · obtain ⟨K, p, q, hK, hq, hqp, ex, ey⟩ := euclid_nat hxu hyv hx hy
    exact ⟨K, p, q, hK, hq, hqp, Or.inl ⟨ex, ey⟩⟩
  · obtain ⟨K, p, q, hK, hq, hqp, ey, ex⟩ := euclid_nat hyu hxv hy hx
    exact ⟨K, p, q, hK, hq, hqp, Or.inr ⟨ey, ex⟩⟩

/-- A passing `multiplesOK a b n` separates `K a` and `K b` for `1 ≤ K ≤ n`. -/
theorem multiples_sound {a b n K : ℕ} (ok : LegFour.multiplesOK a b n = true)
    (pos : 0 < K) (le : K ≤ n) : LegFour.code (K * a) ≠ LegFour.code (K * b) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [LegFour.multiplesOK, Bool.and_eq_true, bne_iff_ne] at ok
    rcases Nat.lt_or_ge K (n + 1) with lt | ge
    · exact ih ok.2 (by omega)
    · have last : K = n + 1 := by omega
      subst last
      exact ok.1

/-- The kernel-checked rows separate both legs of every Euclid triple in range. -/
theorem euclid_differs {K p q : ℕ} (hK : 0 < K) (hq : 0 < q) (hqp : q < p)
    (ha : K * (p * p - q * q) ≤ 10000) (hb : K * (2 * p * q) ≤ 10000) :
    LegFour.code (K * (p * p - q * q)) ≠ LegFour.code (K * (2 * p * q)) := by
  have pq : 2 * p * q ≤ 10000 :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ hK) hb
  have twop : 2 * p ≤ 10000 :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ hq) pq
  have hrow : LegFour.row p = true := LegFour.allRows p (by omega) (by omega)
  have qlim : q ≤ 10000 / (2 * p) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm q (2 * p)]; exact pq)
  have hpair : LegFour.pairOK p q = true := by
    unfold LegFour.row at hrow
    have cell := BoundaryMask.allBefore_sound hrow (i := q - 1) (by omega)
    have back : q - 1 + 1 = q := by omega
    simp only [back] at cell
    exact cell
  unfold LegFour.pairOK at hpair
  have pos : 0 < 2 * p * q := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hq
  have wide : 0 < max (p * p - q * q) (2 * p * q) :=
    Nat.lt_of_lt_of_le pos (le_max_right _ _)
  have kmax : K * max (p * p - q * q) (2 * p * q) ≤ 10000 := by
    rcases Nat.le_total (p * p - q * q) (2 * p * q) with h | h
    · rw [max_eq_right h]
      exact hb
    · rw [max_eq_left h]
      exact ha
  exact multiples_sound hpair hK ((Nat.le_div_iff_mul_le wide).mpr kmax)

end LegFourProof

open LegFourProof in
/-- The packed colouring is proper on the whole leg-pair graph `L_10000`. -/
theorem leg_below_10001 : Colourable legEdge (page 10000) 4 := by
  refine ⟨fun x => colour x.val, ?_⟩
  intro x y adjacent same
  have hx := Finset.mem_Icc.mp x.property
  have hy := Finset.mem_Icc.mp y.property
  rw [legEdge, Bool.and_eq_true, decide_eq_true_eq] at adjacent
  obtain ⟨⟨px, py, -⟩, sq⟩ := adjacent
  have root := of_decide_eq_true (show decide
    ((x.val ^ 2 + y.val ^ 2).sqrt ^ 2 = x.val ^ 2 + y.val ^ 2) = true from sq)
  simp only [Nat.pow_two] at root
  have codes : LegFour.code x.val = LegFour.code y.val := congrArg Fin.val same
  obtain ⟨K, p, q, hK, hq, hqp, legs⟩ := leg_param px py root.symm
  rcases legs with ⟨ex, ey⟩ | ⟨ey, ex⟩
  · refine euclid_differs hK hq hqp (by rw [← ex]; exact hx.2) (by rw [← ey]; exact hy.2) ?_
    rw [← ex, ← ey]
    exact codes
  · refine euclid_differs hK hq hqp (by rw [← ey]; exact hy.2) (by rw [← ex]; exact hx.2) ?_
    rw [← ey, ← ex]
    exact codes.symm

/-- Four colours work on every page through 10000. -/
theorem leg_four_up_to_10000 : ∀ m ≤ 10000, Colourable legEdge (page m) 4 := by
  intro m hm
  apply leg_below_10001.restrict
  intro x hx
  obtain ⟨low, high⟩ := Finset.mem_Icc.mp hx
  exact Finset.mem_Icc.mpr ⟨low, high.trans hm⟩

end PythagoreanPairColouringThresholds
