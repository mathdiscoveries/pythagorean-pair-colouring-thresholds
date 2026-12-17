/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part470

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21160 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1053) ∨ v 1758 ∨ v 1759 ∨ v 1760 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1053 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1758) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1759) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1760) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1757 := (Or.elim (step137 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2215 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21162 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1533) ∨ v 1758 ∨ v 1759 ∨ v 1760 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1533 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1758) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1759) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1760) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1757) := (Or.elim (step2623 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step137 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21164 (v : Nat → Prop) (input : SourceCNF v) : v 1407 ∨ v 1406 ∨ v 1408 ∨ v 1758 ∨ v 1759 ∨ v 1760 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1407) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1406) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1408) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1758) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1759) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1760) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1757) := (Or.elim (step21144 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step137 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21165 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 258) ∨ v 673 ∨ v 675 ∨ v 676 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 258 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 673) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 675) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 676) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 674) := (Or.elim (step616 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step60 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21166 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 474) ∨ v 673 ∨ v 675 ∨ v 676 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 474 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 673) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 675) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 676) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 674) := (Or.elim (step1172 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step60 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21167 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 478) ∨ v 673 ∨ v 675 ∨ v 676 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 478 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 673) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 675) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 676) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 674) := (Or.elim (step1208 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step60 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21168 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 622) ∨ v 673 ∨ v 675 ∨ v 676 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 622 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 673) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 675) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 676) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 674) := (Or.elim (step1504 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step60 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21169 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 878) ∨ v 1273 ∨ v 1275 ∨ v 1276 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 878 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1273) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1275) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1276) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1274) := (Or.elim (step1980 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step106 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21170 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 922) ∨ v 1273 ∨ v 1275 ∨ v 1276 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 922 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1273) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1275) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1276) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1274) := (Or.elim (step2036 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step106 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21171 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1438) ∨ v 1273 ∨ v 1275 ∨ v 1276 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1438 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1273) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1275) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1276) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1274) := (Or.elim (step2424 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step106 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21172 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1922) ∨ v 1273 ∨ v 1275 ∨ v 1276 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1922 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1273) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1275) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1276) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1274 := (Or.elim (step106 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2428 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21173 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 579) ∨ v 1389 ∨ v 1390 ∨ v 1392 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 579 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1389) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1390) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1392) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1391) := (Or.elim (step1457 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step112 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21174 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 959) ∨ v 1389 ∨ v 1390 ∨ v 1392 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 959 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1389) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1390) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1392) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1391) := (Or.elim (step2105 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step112 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21175 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1007) ∨ v 1389 ∨ v 1390 ∨ v 1392 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1007 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1389) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1390) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1392) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1391) := (Or.elim (step2153 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step112 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21176 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1043) ∨ v 1389 ∨ v 1390 ∨ v 1392 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1043 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1389) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1390) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1392) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1391) := (Or.elim (step2189 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step112 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21177 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1507) ∨ v 1389 ∨ v 1390 ∨ v 1392 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1507 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1389) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1390) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1392) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1391) := (Or.elim (step2497 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step112 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21178 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1739) ∨ v 1389 ∨ v 1390 ∨ v 1392 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1739 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1389) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1390) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1392) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1391) := (Or.elim (step2501 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step112 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21179 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 778) ∨ v 2025 ∨ v 2027 ∨ v 2028 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 778 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2025) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2027) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2028) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2026) := (Or.elim (step1836 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step153 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21180 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1426) ∨ v 2025 ∨ v 2027 ∨ v 2028 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1426 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2025) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2027) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2028) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2026) := (Or.elim (step2548 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step153 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21181 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1438) ∨ v 2025 ∨ v 2027 ∨ v 2028 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1438 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2025) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2027) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2028) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2026) := (Or.elim (step2584 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step153 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21185 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 517) ∨ v 310 ∨ v 311 ∨ v 312 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 517 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 310) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 311) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 312) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 309) := (Or.elim (step731 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step24 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21186 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 637) ∨ v 310 ∨ v 311 ∨ v 312 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 637 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 310) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 311) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 312) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 309) := (Or.elim (step735 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step24 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21188 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2037) ∨ v 310 ∨ v 311 ∨ v 312 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2037 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 310) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 311) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 312) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 309 := (Or.elim (step24 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step743 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21189 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 336) ∨ v 137 ∨ v 138 ∨ v 139 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 336 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 137) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 138) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 139) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 140) := (Or.elim (step198 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step3 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))
end Pair154Certificate
