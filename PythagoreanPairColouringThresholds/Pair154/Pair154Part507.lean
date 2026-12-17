/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part506

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22090 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 363) ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 363 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 335) := (Or.elim (step793 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22091 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 419) ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 419 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 335) := (Or.elim (step797 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22092 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 447) ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 447 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 335) := (Or.elim (step801 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22093 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 539) ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 539 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 335) := (Or.elim (step809 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22094 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 559) ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 559 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 335) := (Or.elim (step813 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22095 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 747) ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 747 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 335) := (Or.elim (step817 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22096 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1151) ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1151 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 335) := (Or.elim (step825 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22097 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1199) ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1199 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 335) := (Or.elim (step829 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22098 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1779) ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1779 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 335) := (Or.elim (step833 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22099 (v : Nat → Prop) (input : SourceCNF v) : v 464 ∨ v 333 ∨ v 334 ∨ v 336 ∨ v 461 ∨ v 462 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 464) := fun z => denied (Or.inl z)
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 461) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 462) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 335 := (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21150 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step22100 (v : Nat → Prop) (input : SourceCNF v) : v 817 ∨ v 333 ∨ v 334 ∨ v 336 ∨ v 818 ∨ v 820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 817) := fun z => denied (Or.inl z)
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 818) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 820) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 335) := (Or.elim (step21204 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22101 (v : Nat → Prop) (input : SourceCNF v) : v 250 ∨ v 249 ∨ v 252 ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 250) := fun z => denied (Or.inl z)
  have h1 : (¬ v 249) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 252) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 333) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 335) := (Or.elim (step21933 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22102 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 180) ∨ v 1341 ∨ v 1342 ∨ v 1343 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 180 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1341) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1344) := (Or.elim (step370 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22103 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 560) ∨ v 1341 ∨ v 1342 ∨ v 1343 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 560 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1341) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1344) := (Or.elim (step1390 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22104 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 792) ∨ v 1341 ∨ v 1342 ∨ v 1343 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 792 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1341) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1344) := (Or.elim (step1850 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22105 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1008) ∨ v 1341 ∨ v 1342 ∨ v 1343 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1008 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1341) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1344) := (Or.elim (step2150 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22106 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1360) ∨ v 1341 ∨ v 1342 ∨ v 1343 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1360 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1341) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1344) := (Or.elim (step2454 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22107 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1400) ∨ v 1341 ∨ v 1342 ∨ v 1343 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1400 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1341) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1344) := (Or.elim (step2458 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22108 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1456) ∨ v 1341 ∨ v 1342 ∨ v 1343 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1456 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1341) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1344) := (Or.elim (step2462 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22109 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1508) ∨ v 1341 ∨ v 1342 ∨ v 1343 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1508 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1341) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1344) := (Or.elim (step2466 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22110 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1560) ∨ v 1341 ∨ v 1342 ∨ v 1343 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1560 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1341) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1344) := (Or.elim (step2474 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22111 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2020) ∨ v 1341 ∨ v 1342 ∨ v 1343 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2020 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1341) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1344) := (Or.elim (step2482 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22112 (v : Nat → Prop) (input : SourceCNF v) : v 1678 ∨ v 1341 ∨ v 1342 ∨ v 1343 ∨ v 1677 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1678) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1341) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1677) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1344 := (Or.elim (step110 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step21583 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22113 (v : Nat → Prop) (input : SourceCNF v) : v 206 ∨ v 205 ∨ v 207 ∨ v 1341 ∨ v 1342 ∨ v 1343 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 206) := fun z => denied (Or.inl z)
  have h1 : (¬ v 205) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 207) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1341) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1342) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1343) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1344) := (Or.elim (step21609 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step110 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))
end Pair154Certificate
