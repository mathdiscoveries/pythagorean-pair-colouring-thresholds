/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part499

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21917 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1079) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1079 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step2229 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21918 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1151) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1151 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step2301 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21919 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1275) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1275 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step2425 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21920 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1299) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1299 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step2441 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21921 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1499) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1499 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step2553 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21923 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1799) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1799 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step2569 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21924 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1919) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1919 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step2573 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21925 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1923) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1923 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step2577 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21926 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2027) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2027 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step2585 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21927 (v : Nat → Prop) (input : SourceCNF v) : v 1938 ∨ v 1437 ∨ v 1438 ∨ v 1440 ∨ v 1937 ∨ v 1940 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1938) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1937) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1940) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1439) := (Or.elim (step21147 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21928 (v : Nat → Prop) (input : SourceCNF v) : v 1558 ∨ v 1437 ∨ v 1438 ∨ v 1440 ∨ v 1557 ∨ v 1560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1558) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1557) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1560) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1439 := (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21317 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21929 (v : Nat → Prop) (input : SourceCNF v) : v 1428 ∨ v 1425 ∨ v 1426 ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1428) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1425) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1426) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1437) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1439) := (Or.elim (step21474 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21930 (v : Nat → Prop) (input : SourceCNF v) : v 1629 ∨ v 1437 ∨ v 1438 ∨ v 1440 ∨ v 1630 ∨ v 1632 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1629) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1630) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1632) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1439 := (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21741 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21931 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 239) ∨ v 249 ∨ v 250 ∨ v 252 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 239 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 249) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 250) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 252) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 251) := (Or.elim (step505 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step17 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21932 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 259) ∨ v 249 ∨ v 250 ∨ v 252 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 259 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 249) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 250) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 252) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 251) := (Or.elim (step557 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step17 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21933 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 335) ∨ v 249 ∨ v 250 ∨ v 252 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 335 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 249) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 250) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 252) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 251) := (Or.elim (step561 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step17 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21934 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 347) ∨ v 249 ∨ v 250 ∨ v 252 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 347 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 249) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 250) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 252) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 251) := (Or.elim (step565 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step17 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21935 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 419) ∨ v 249 ∨ v 250 ∨ v 252 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 419 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 249) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 250) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 252) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 251) := (Or.elim (step569 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step17 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21936 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 863) ∨ v 249 ∨ v 250 ∨ v 252 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 863 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 249) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 250) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 252) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 251) := (Or.elim (step573 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step17 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21937 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 899) ∨ v 249 ∨ v 250 ∨ v 252 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 899 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 249) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 250) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 252) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 251) := (Or.elim (step577 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step17 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21938 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1119) ∨ v 249 ∨ v 250 ∨ v 252 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1119 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 249) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 250) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 252) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 251) := (Or.elim (step581 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step17 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21940 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 239) ∨ v 297 ∨ v 298 ∨ v 300 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 239 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 300) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 299) := (Or.elim (step513 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step22 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21941 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 339) ∨ v 297 ∨ v 298 ∨ v 300 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 339 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 300) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 299) := (Or.elim (step689 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step22 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21942 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 399) ∨ v 297 ∨ v 298 ∨ v 300 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 399 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 300) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 299) := (Or.elim (step693 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step22 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
