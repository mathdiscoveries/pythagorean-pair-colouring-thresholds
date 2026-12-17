/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part468

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21073 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 125) ∨ v 158 ∨ v 159 ∨ v 160 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 125 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 158) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 159) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 160) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 157) := (Or.elim (step155 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step6 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21081 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1053) ∨ v 790 ∨ v 791 ∨ v 792 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1053 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 790) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 791) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 792) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 789) := (Or.elim (step1839 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step70 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21082 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1317) ∨ v 790 ∨ v 791 ∨ v 792 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1317 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 790) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 791) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 792) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 789 := (Or.elim (step70 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1843 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21087 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 477) ∨ v 198 ∨ v 199 ∨ v 200 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 477 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 198) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 199) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 200) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 197 := (Or.elim (step11 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step419 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21091 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 557) ∨ v 1058 ∨ v 1059 ∨ v 1060 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 557 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1058) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1059) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1060) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1057 := (Or.elim (step91 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1383 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21096 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1557) ∨ v 1510 ∨ v 1511 ∨ v 1512 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1557 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1510) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1511) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1512) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1509) := (Or.elim (step2607 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step123 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21100 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 838) ∨ v 2013 ∨ v 2015 ∨ v 2016 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 838 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2013) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2015) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2016) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2014) := (Or.elim (step1940 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step151 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21103 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1818) ∨ v 2013 ∨ v 2015 ∨ v 2016 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1818 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2013) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2015) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2016) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2014) := (Or.elim (step2744 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step151 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21105 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2038) ∨ v 2013 ∨ v 2015 ∨ v 2016 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2038 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2013) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2015) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2016) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 2014 := (Or.elim (step151 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2784 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21106 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 574) ∨ v 1773 ∨ v 1775 ∨ v 1776 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 574 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1773) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1775) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1776) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1774) := (Or.elim (step1452 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step139 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21108 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1678) ∨ v 1773 ∨ v 1775 ∨ v 1776 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1678 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1773) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1775) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1776) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1774 := (Or.elim (step139 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2692 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21110 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 397) ∨ v 2018 ∨ v 2019 ∨ v 2020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 397 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2018) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2019) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2020) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 2017) := (Or.elim (step1011 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step152 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21112 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1505) ∨ v 2018 ∨ v 2019 ∨ v 2020 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1505 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 2018) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 2019) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2020) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 2017 := (Or.elim (step152 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2603 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21115 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 756) ∨ v 1041 ∨ v 1042 ∨ v 1043 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 756 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1041) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1042) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1043) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1044) := (Or.elim (step1770 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step89 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21116 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1392) ∨ v 1041 ∨ v 1042 ∨ v 1043 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1392 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1041) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1042) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1043) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1044) := (Or.elim (step2190 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step89 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21120 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 957) ∨ v 510 ∨ v 511 ∨ v 512 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 957 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 510) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 511) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 512) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 509 := (Or.elim (step46 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1275 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21123 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 574) ∨ v 1221 ∨ v 1223 ∨ v 1224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 574 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1222) := (Or.elim (step1436 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step102 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21124 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 830) ∨ v 1221 ∨ v 1223 ∨ v 1224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 830 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1222) := (Or.elim (step1908 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step102 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21126 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1478) ∨ v 1221 ∨ v 1223 ∨ v 1224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1478 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1222) := (Or.elim (step2364 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step102 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21127 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1630) ∨ v 1221 ∨ v 1223 ∨ v 1224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1630 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1222) := (Or.elim (step2368 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step102 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21128 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2038) ∨ v 1221 ∨ v 1223 ∨ v 1224 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2038 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1221) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1223) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1224) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1222) := (Or.elim (step2372 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step102 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21129 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 478) ∨ v 1477 ∨ v 1479 ∨ v 1480 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 478 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1479) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1480) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1478) := (Or.elim (step1236 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step120 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21130 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 830) ∨ v 1477 ∨ v 1479 ∨ v 1480 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 830 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1479) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1480) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1478) := (Or.elim (step1912 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step120 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21131 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1398) ∨ v 1477 ∨ v 1479 ∨ v 1480 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1398 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1479) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1480) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1478) := (Or.elim (step2504 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step120 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
