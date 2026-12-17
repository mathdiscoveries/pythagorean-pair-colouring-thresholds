/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part498

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21893 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1437) ∨ v 1150 ∨ v 1151 ∨ v 1152 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1437 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1150) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1149) := (Or.elim (step2299 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step97 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21894 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1533) ∨ v 1150 ∨ v 1151 ∨ v 1152 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1533 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1150) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1149) := (Or.elim (step2303 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step97 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21895 (v : Nat → Prop) (input : SourceCNF v) : v 1159 ∨ v 1150 ∨ v 1151 ∨ v 1152 ∨ v 1158 ∨ v 1160 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1159) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1150) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1158) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1160) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1149) := (Or.elim (step21276 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step97 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21896 (v : Nat → Prop) (input : SourceCNF v) : v 862 ∨ v 863 ∨ v 864 ∨ v 1150 ∨ v 1151 ∨ v 1152 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 862) := fun z => denied (Or.inl z)
  have h1 : (¬ v 863) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 864) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1150) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1149) := (Or.elim (step21647 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step97 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21897 (v : Nat → Prop) (input : SourceCNF v) : v 1920 ∨ v 1150 ∨ v 1151 ∨ v 1152 ∨ v 1918 ∨ v 1919 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1920) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1150) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1152) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1918) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1149 := (Or.elim (step97 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21684 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step21898 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 539) ∨ v 1505 ∨ v 1506 ∨ v 1508 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 539 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1505) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1506) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1508) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1507) := (Or.elim (step1353 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step122 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21899 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 579) ∨ v 1505 ∨ v 1506 ∨ v 1508 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 579 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1505) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1506) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1508) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1507) := (Or.elim (step1461 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step122 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21900 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1039) ∨ v 1505 ∨ v 1506 ∨ v 1508 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1039 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1505) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1506) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1508) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1507) := (Or.elim (step2185 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step122 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21901 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1091) ∨ v 1505 ∨ v 1506 ∨ v 1508 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1091 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1505) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1506) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1508) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1507) := (Or.elim (step2253 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step122 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21902 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1343) ∨ v 1505 ∨ v 1506 ∨ v 1508 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1343 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1505) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1506) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1508) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1507) := (Or.elim (step2465 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step122 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21903 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1407) ∨ v 1505 ∨ v 1506 ∨ v 1508 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1407 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1505) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1506) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1508) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1507) := (Or.elim (step2521 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step122 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21904 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2019) ∨ v 1505 ∨ v 1506 ∨ v 1508 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2019 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1505) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1506) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1508) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1507) := (Or.elim (step2605 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step122 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21905 (v : Nat → Prop) (input : SourceCNF v) : v 1390 ∨ v 1389 ∨ v 1392 ∨ v 1505 ∨ v 1506 ∨ v 1508 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1390) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1389) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1392) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1505) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1506) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1508) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1507) := (Or.elim (step21177 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step122 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21906 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 288) ∨ v 1277 ∨ v 1278 ∨ v 1279 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 288 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1277) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1278) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1279) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1280) := (Or.elim (step678 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step107 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21907 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 624) ∨ v 1277 ∨ v 1278 ∨ v 1279 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 624 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1277) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1278) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1279) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1280) := (Or.elim (step1526 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step107 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21908 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 768) ∨ v 1277 ∨ v 1278 ∨ v 1279 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 768 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1277) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1278) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1279) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1280) := (Or.elim (step1798 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step107 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21909 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 960) ∨ v 1277 ∨ v 1278 ∨ v 1279 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 960 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1277) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1278) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1279) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1280) := (Or.elim (step2102 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step107 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21910 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1344) ∨ v 1277 ∨ v 1278 ∨ v 1279 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1344 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1277) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1278) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1279) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1280) := (Or.elim (step2434 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step107 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21911 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1600) ∨ v 1277 ∨ v 1278 ∨ v 1279 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1600 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1277) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1278) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1279) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1280) := (Or.elim (step2438 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step107 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21912 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 419) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 419 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step1081 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21913 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 599) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 599 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step1481 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21914 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 767) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 767 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step1801 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21915 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 863) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 863 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step1961 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21916 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 895) ∨ v 1437 ∨ v 1438 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 895 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1437) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1438) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1439) := (Or.elim (step1997 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step117 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
