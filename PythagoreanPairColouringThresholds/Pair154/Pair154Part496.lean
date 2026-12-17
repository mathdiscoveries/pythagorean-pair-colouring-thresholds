/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part495

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21819 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1020) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1020 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1222 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21820 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1152) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1152 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1226 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21821 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1248) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1248 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1230 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21822 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1400) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1400 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1234 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21824 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1768) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1768 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1242 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21825 (v : Nat → Prop) (input : SourceCNF v) : v 138 ∨ v 137 ∨ v 139 ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 138) := fun z => denied (Or.inl z)
  have h1 : (¬ v 137) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 139) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 477) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 480) := (Or.elim (step21191 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21826 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 144) ∨ v 637 ∨ v 638 ∨ v 639 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 144 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 640) := (Or.elim (step242 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21827 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 312) ∨ v 637 ∨ v 638 ∨ v 639 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 312 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 640) := (Or.elim (step738 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21828 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 384) ∨ v 637 ∨ v 638 ∨ v 639 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 384 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 640) := (Or.elim (step942 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21829 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 512) ∨ v 637 ∨ v 638 ∨ v 639 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 512 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 640) := (Or.elim (step1274 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21830 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 800) ∨ v 637 ∨ v 638 ∨ v 639 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 800 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 640) := (Or.elim (step1546 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21831 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 924) ∨ v 637 ∨ v 638 ∨ v 639 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 924 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 640) := (Or.elim (step1550 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21832 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 928) ∨ v 637 ∨ v 638 ∨ v 639 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 928 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 640) := (Or.elim (step1554 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21833 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1200) ∨ v 637 ∨ v 638 ∨ v 639 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1200 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 640) := (Or.elim (step1558 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21834 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1360) ∨ v 637 ∨ v 638 ∨ v 639 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1360 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 640) := (Or.elim (step1562 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21835 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1536) ∨ v 637 ∨ v 638 ∨ v 639 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1536 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 640) := (Or.elim (step1566 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21836 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1664) ∨ v 637 ∨ v 638 ∨ v 639 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1664 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 640) := (Or.elim (step1570 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21837 (v : Nat → Prop) (input : SourceCNF v) : v 670 ∨ v 637 ∨ v 638 ∨ v 639 ∨ v 669 ∨ v 671 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 670) := fun z => denied (Or.inl z)
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 669) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 671) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 640) := (Or.elim (step21693 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21838 (v : Nat → Prop) (input : SourceCNF v) : v 477 ∨ v 478 ∨ v 479 ∨ v 637 ∨ v 638 ∨ v 639 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 477) := fun z => denied (Or.inl z)
  have h1 : (¬ v 478) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 637) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 639) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 640) := (Or.elim (step21815 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step57 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21839 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 143) ∨ v 177 ∨ v 178 ∨ v 180 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 143 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 177) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 178) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 180) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 179) := (Or.elim (step217 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step9 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21840 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 203) ∨ v 177 ∨ v 178 ∨ v 180 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 203 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 177) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 178) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 180) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 179) := (Or.elim (step341 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step9 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21841 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 239) ∨ v 177 ∨ v 178 ∨ v 180 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 239 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 177) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 178) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 180) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 179) := (Or.elim (step345 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step9 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21842 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 299) ∨ v 177 ∨ v 178 ∨ v 180 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 299 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 177) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 178) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 180) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 179) := (Or.elim (step349 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step9 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21843 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 431) ∨ v 177 ∨ v 178 ∨ v 180 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 431 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 177) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 178) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 180) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 179) := (Or.elim (step353 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step9 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
