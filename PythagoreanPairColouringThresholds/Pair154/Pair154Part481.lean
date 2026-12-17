/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part480

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21437 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 703) ∨ v 1317 ∨ v 1318 ∨ v 1320 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 703 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1320) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1319) := (Or.elim (step1689 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step109 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21438 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 791) ∨ v 1317 ∨ v 1318 ∨ v 1320 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 791 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1320) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1319) := (Or.elim (step1845 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step109 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21439 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1055) ∨ v 1317 ∨ v 1318 ∨ v 1320 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1055 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1318) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1320) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1319) := (Or.elim (step2209 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step109 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21442 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 677) ∨ v 1054 ∨ v 1055 ∨ v 1056 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 677 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1054) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1055) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1056) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1053) := (Or.elim (step1647 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step90 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21443 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1097) ∨ v 1054 ∨ v 1055 ∨ v 1056 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1097 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1054) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1055) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1056) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1053) := (Or.elim (step2199 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step90 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21444 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1257) ∨ v 1054 ∨ v 1055 ∨ v 1056 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1257 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1054) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1055) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1056) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1053) := (Or.elim (step2203 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step90 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21445 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1317) ∨ v 1054 ∨ v 1055 ∨ v 1056 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1317 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1054) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1055) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1056) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1053) := (Or.elim (step2207 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step90 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21446 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1977) ∨ v 1054 ∨ v 1055 ∨ v 1056 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1977 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1054) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1055) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1056) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1053) := (Or.elim (step2219 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step90 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21447 (v : Nat → Prop) (input : SourceCNF v) : v 790 ∨ v 791 ∨ v 792 ∨ v 1054 ∨ v 1055 ∨ v 1056 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 790) := fun z => denied (Or.inl z)
  have h1 : (¬ v 791) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 792) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1054) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1055) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1056) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1053 := (Or.elim (step90 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21081 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step21449 (v : Nat → Prop) (input : SourceCNF v) : v 1407 ∨ v 1054 ∨ v 1055 ∨ v 1056 ∨ v 1406 ∨ v 1408 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1407) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1054) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1055) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1056) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1406) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1408) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1053) := (Or.elim (step21140 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step90 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21450 (v : Nat → Prop) (input : SourceCNF v) : v 1760 ∨ v 1054 ∨ v 1055 ∨ v 1056 ∨ v 1758 ∨ v 1759 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1760) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1054) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1055) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1056) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1758) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1759) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1053) := (Or.elim (step21160 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step90 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21451 (v : Nat → Prop) (input : SourceCNF v) : v 308 ∨ v 306 ∨ v 307 ∨ v 1054 ∨ v 1055 ∨ v 1056 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 308) := fun z => denied (Or.inl z)
  have h1 : (¬ v 306) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 307) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1054) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1055) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1056) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1053 := (Or.elim (step90 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21433 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step21452 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 525) ∨ v 702 ∨ v 703 ∨ v 704 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 525 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 702) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 703) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 704) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 701) := (Or.elim (step1299 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step63 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21453 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 737) ∨ v 702 ∨ v 703 ∨ v 704 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 737 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 702) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 703) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 704) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 701) := (Or.elim (step1675 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step63 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21455 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 877) ∨ v 702 ∨ v 703 ∨ v 704 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 877 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 702) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 703) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 704) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 701 := (Or.elim (step63 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1683 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21457 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1869) ∨ v 702 ∨ v 703 ∨ v 704 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1869 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 702) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 703) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 704) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 701) := (Or.elim (step1691 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step63 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21458 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1997) ∨ v 702 ∨ v 703 ∨ v 704 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1997 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 702) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 703) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 704) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 701) := (Or.elim (step1695 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step63 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21459 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 621) ∨ v 1922 ∨ v 1923 ∨ v 1924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 621 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1921) := (Or.elim (step1531 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step146 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21460 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 737) ∨ v 1922 ∨ v 1923 ∨ v 1924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 737 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1921) := (Or.elim (step1751 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step146 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21461 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1273) ∨ v 1922 ∨ v 1923 ∨ v 1924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1273 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1921) := (Or.elim (step2427 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step146 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21462 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1437) ∨ v 1922 ∨ v 1923 ∨ v 1924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1437 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1921) := (Or.elim (step2575 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step146 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21463 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1773) ∨ v 1922 ∨ v 1923 ∨ v 1924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1773 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1921) := (Or.elim (step2731 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step146 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21464 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1817) ∨ v 1922 ∨ v 1923 ∨ v 1924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1817 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1921) := (Or.elim (step2739 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step146 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21465 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1917) ∨ v 1922 ∨ v 1923 ∨ v 1924 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1917 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1922) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1923) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1924) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1921) := (Or.elim (step2767 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step146 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
