/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part477

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21360 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 898) ∨ v 1085 ∨ v 1087 ∨ v 1088 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 898 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1085) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1087) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1088) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1086) := (Or.elim (step2016 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step93 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21361 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 958) ∨ v 1085 ∨ v 1087 ∨ v 1088 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 958 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1085) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1087) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1088) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1086) := (Or.elim (step2088 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step93 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21362 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1358) ∨ v 1085 ∨ v 1087 ∨ v 1088 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1358 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1085) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1087) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1088) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1086) := (Or.elim (step2236 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step93 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21363 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2038) ∨ v 1085 ∨ v 1087 ∨ v 1088 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2038 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1085) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1087) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1088) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1086 := (Or.elim (step93 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2240 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21364 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 527) ∨ v 1969 ∨ v 1970 ∨ v 1972 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 527 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1969) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1970) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1972) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1971) := (Or.elim (step1329 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step148 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21365 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 927) ∨ v 1969 ∨ v 1970 ∨ v 1972 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 927 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1969) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1970) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1972) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1971) := (Or.elim (step2057 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step148 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21366 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1359) ∨ v 1969 ∨ v 1970 ∨ v 1972 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1359 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1969) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1970) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1972) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1971) := (Or.elim (step2493 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step148 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21367 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1427) ∨ v 1969 ∨ v 1970 ∨ v 1972 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1427 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1969) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1970) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1972) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1971) := (Or.elim (step2545 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step148 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21368 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1739) ∨ v 1969 ∨ v 1970 ∨ v 1972 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1739 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1969) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1970) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1972) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1971) := (Or.elim (step2725 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step148 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21369 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1871) ∨ v 1969 ∨ v 1970 ∨ v 1972 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1871 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1969) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1970) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1972) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1971) := (Or.elim (step2749 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step148 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21371 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 337) ∨ v 202 ∨ v 203 ∨ v 204 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 337 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 202) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 203) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 204) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 201) := (Or.elim (step427 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step12 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21372 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 557) ∨ v 202 ∨ v 203 ∨ v 204 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 557 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 202) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 203) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 204) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 201) := (Or.elim (step431 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step12 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21373 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1725) ∨ v 202 ∨ v 203 ∨ v 204 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1725 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 202) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 203) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 204) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 201) := (Or.elim (step435 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step12 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21374 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1737) ∨ v 202 ∨ v 203 ∨ v 204 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1737 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 202) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 203) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 204) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 201) := (Or.elim (step439 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step12 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21375 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 204) ∨ v 1725 ∨ v 1726 ∨ v 1727 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 204 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1725) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1726) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1727) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1728) := (Or.elim (step438 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step135 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21376 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 504) ∨ v 1725 ∨ v 1726 ∨ v 1727 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 504 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1725) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1726) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1727) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1728) := (Or.elim (step1266 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step135 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21377 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 720) ∨ v 1725 ∨ v 1726 ∨ v 1727 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 720 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1725) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1726) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1727) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1728) := (Or.elim (step1742 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step135 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21379 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1740) ∨ v 1725 ∨ v 1726 ∨ v 1727 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1740 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1725) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1726) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1727) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1728) := (Or.elim (step2710 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step135 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21380 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1800) ∨ v 1725 ∨ v 1726 ∨ v 1727 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1800 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1725) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1726) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1727) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1728) := (Or.elim (step2714 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step135 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21381 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1872) ∨ v 1725 ∨ v 1726 ∨ v 1727 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1872 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1725) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1726) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1727) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1728) := (Or.elim (step2718 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step135 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21382 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1980) ∨ v 1725 ∨ v 1726 ∨ v 1727 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1980 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1725) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1726) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1727) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1728) := (Or.elim (step2722 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step135 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21383 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 703) ∨ v 1869 ∨ v 1870 ∨ v 1872 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 703 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1869) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1870) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1872) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1871) := (Or.elim (step1693 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step143 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21384 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 719) ∨ v 1869 ∨ v 1870 ∨ v 1872 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 719 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1869) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1870) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1872) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1871) := (Or.elim (step1745 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step143 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21385 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 779) ∨ v 1869 ∨ v 1870 ∨ v 1872 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 779 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1869) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1870) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1872) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1871) := (Or.elim (step1833 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step143 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
