/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.Graph
public import PythagoreanPairColouringThresholds.Boundary.Mask

public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds

/-- Each stored colour contains the square of every vertex assigned that colour. -/
structure MaskColouring (k n m : ℕ) where
  colour : ℕ → Fin k
  bank : ℕ → ℕ → ℕ
  squares : ℕ → ℕ
  bound : n*n + n*n < (m+1)*(m+1)
  sq_mem : ∀ z, 0 < z → z ≤ m → BoundaryMask.contains squares (z*z) = true
  mem : ∀ x, 0 < x → x ≤ n → BoundaryMask.contains (bank (colour x).val) (x*x) = true
  sum_clear : ∀ x, 0 < x → x ≤ n →
    BoundaryMask.separated (x*x) squares (bank (colour x).val) = true

namespace MaskColouring

private theorem square_mem {k n m v : ℕ} (data : MaskColouring k n m)
    (pos : 0 < v) (small : v ≤ n*n+n*n) (sq : square v = true) :
    BoundaryMask.contains data.squares v = true := by
  have eq : v.sqrt * v.sqrt = v := by simpa [square, Nat.pow_two] using sq
  have low : 0 < v.sqrt := by
    by_contra! hz
    have zero : v.sqrt = 0 := by omega
    simp [zero] at eq
    omega
  have high : v.sqrt ≤ m := by
    by_contra! h
    have le := Nat.mul_self_le_mul_self (show m+1 ≤ v.sqrt by omega)
    have cap := data.bound
    omega
  rw [← eq]
  exact data.sq_mem _ low high

private theorem sum_impossible {k n m x y : ℕ} (data : MaskColouring k n m)
    (px : 0 < x) (py : 0 < y) (hx : x ≤ n) (hy : y ≤ n)
    (same : data.colour x = data.colour y) (sq : square (x^2+y^2) = true) : False := by
  have sy := data.mem y py hy
  rw [← same] at sy
  have no := BoundaryMask.separated_excludes (data.sum_clear x px hx) sy
  have yes := data.square_mem (v := x*x+y*y) (by have := Nat.mul_pos px px; omega)
    (Nat.add_le_add (Nat.mul_self_le_mul_self hx) (Nat.mul_self_le_mul_self hy))
    (by simpa only [Nat.pow_two] using sq)
  rw [yes] at no
  contradiction

theorem leg {k n m : ℕ} (data : MaskColouring k n m) : Colourable legEdge (page n) k := by
  refine ⟨fun x => data.colour x.val, ?_⟩
  intro x y adjacent same
  have hx := Finset.mem_Icc.mp x.property
  have hy := Finset.mem_Icc.mp y.property
  rw [legEdge, Bool.and_eq_true] at adjacent
  exact data.sum_impossible hx.1 hy.1 hx.2 hy.2 same adjacent.2

private theorem diff_impossible {k n m : ℕ} (data : MaskColouring k n m)
    (diff_clear : ∀ x, 0 < x → x ≤ n →
      BoundaryMask.separated (x*x) (data.bank (data.colour x).val) data.squares = true)
    {x y : ℕ} (px : 0 < x) (lt : x < y) (hy : y ≤ n)
    (same : data.colour x = data.colour y) (sq : square (y^2-x^2) = true) : False := by
  have sxy := Nat.mul_self_lt_mul_self lt
  have sqPos : 0 < y*y-x*x := by omega
  have sqUp : y*y-x*x ≤ n*n+n*n := by have := Nat.mul_self_le_mul_self hy; omega
  have smaller := data.square_mem sqPos sqUp (by simpa only [Nat.pow_two] using sq)
  have no := BoundaryMask.separated_excludes (diff_clear x px (Nat.le_trans (Nat.le_of_lt lt) hy)) smaller
  have ident : x*x + (y*y-x*x) = y*y := by omega
  rw [ident, same, data.mem y (by omega) hy] at no
  contradiction

theorem pair {k n m : ℕ} (data : MaskColouring k n m)
    (diff_clear : ∀ x, 0 < x → x ≤ n →
      BoundaryMask.separated (x*x) (data.bank (data.colour x).val) data.squares = true) :
    Colourable pairEdge (page n) k := by
  refine ⟨fun x => data.colour x.val, ?_⟩
  intro x y adjacent same
  have hx := Finset.mem_Icc.mp x.property
  have hy := Finset.mem_Icc.mp y.property
  rw [pairEdge, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at adjacent
  rcases adjacent.2 with sum | diff
  · exact data.sum_impossible hx.1 hy.1 hx.2 hy.2 same sum
  · rcases lt_or_gt_of_ne adjacent.1.2.2 with less | greater
    · rw [max_eq_right less.le, min_eq_left less.le] at diff
      exact data.diff_impossible diff_clear hx.1 less hy.2 same diff
    · rw [max_eq_left greater.le, min_eq_right greater.le] at diff
      exact data.diff_impossible diff_clear hy.1 greater hx.2 same.symm diff

end MaskColouring
end PythagoreanPairColouringThresholds
