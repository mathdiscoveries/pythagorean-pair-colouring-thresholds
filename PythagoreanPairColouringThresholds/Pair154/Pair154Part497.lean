/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part496

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21844 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 467) ∨ v 177 ∨ v 178 ∨ v 180 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 467 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 177) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 178) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 180) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 179) := (Or.elim (step357 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step9 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21845 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 799) ∨ v 177 ∨ v 178 ∨ v 180 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 799 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 177) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 178) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 180) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 179) := (Or.elim (step361 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step9 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21846 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1343) ∨ v 177 ∨ v 178 ∨ v 180 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1343 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 177) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 178) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 180) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 179 := (Or.elim (step9 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step369 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21847 (v : Nat → Prop) (input : SourceCNF v) : v 817 ∨ v 177 ∨ v 178 ∨ v 180 ∨ v 818 ∨ v 820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 817) := fun z => denied (Or.inl z)
  have h1 : (¬ v 177) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 178) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 180) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 818) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 820) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 179) := (Or.elim (step21203 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step9 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21848 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 558) ∨ v 1453 ∨ v 1455 ∨ v 1456 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 558 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1453) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1455) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1456) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1454) := (Or.elim (step1392 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step118 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21849 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 958) ∨ v 1453 ∨ v 1455 ∨ v 1456 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 958 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1453) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1455) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1456) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1454) := (Or.elim (step2108 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step118 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21850 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1090) ∨ v 1453 ∨ v 1455 ∨ v 1456 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1090 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1453) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1455) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1456) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1454) := (Or.elim (step2248 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step118 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21851 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1342) ∨ v 1453 ∨ v 1455 ∨ v 1456 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1342 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1453) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1455) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1456) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1454) := (Or.elim (step2460 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step118 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21852 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1458) ∨ v 1453 ∨ v 1455 ∨ v 1456 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1458 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1453) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1455) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1456) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1454) := (Or.elim (step2588 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step118 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21853 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1818) ∨ v 1453 ∨ v 1455 ∨ v 1456 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1818 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1453) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1455) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1456) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1454 := (Or.elim (step118 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2592 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21854 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 130) ∨ v 221 ∨ v 223 ∨ v 224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 130 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 222) := (Or.elim (step184 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step15 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21855 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 258) ∨ v 221 ∨ v 223 ∨ v 224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 258 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 222) := (Or.elim (step472 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step15 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21856 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 278) ∨ v 221 ∨ v 223 ∨ v 224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 278 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 222) := (Or.elim (step476 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step15 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21857 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 358) ∨ v 221 ∨ v 223 ∨ v 224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 358 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 222) := (Or.elim (step480 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step15 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21858 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 418) ∨ v 221 ∨ v 223 ∨ v 224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 418 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 222) := (Or.elim (step484 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step15 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21859 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 474) ∨ v 221 ∨ v 223 ∨ v 224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 474 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 222 := (Or.elim (step15 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step488 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21860 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 766) ∨ v 221 ∨ v 223 ∨ v 224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 766 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 222) := (Or.elim (step492 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step15 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21861 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 798) ∨ v 221 ∨ v 223 ∨ v 224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 798 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 222) := (Or.elim (step496 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step15 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21862 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1558) ∨ v 221 ∨ v 223 ∨ v 224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1558 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 222) := (Or.elim (step500 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step15 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21863 (v : Nat → Prop) (input : SourceCNF v) : v 168 ∨ v 165 ∨ v 167 ∨ v 221 ∨ v 223 ∨ v 224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 168) := fun z => denied (Or.inl z)
  have h1 : (¬ v 165) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 167) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 221) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 223) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 224) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 222) := (Or.elim (step21236 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step15 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21864 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 259) ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 259 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1697) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1699) := (Or.elim (step625 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step133 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21865 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 347) ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 347 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1697) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1699) := (Or.elim (step861 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step133 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21866 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 475) ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 475 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1697) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1699) := (Or.elim (step1181 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step133 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21867 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 671) ∨ v 1697 ∨ v 1698 ∨ v 1700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 671 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1697) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1699) := (Or.elim (step1645 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step133 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
