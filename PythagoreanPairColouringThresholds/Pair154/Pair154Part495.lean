/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part494

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21794 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1557) ∨ v 598 ∨ v 599 ∨ v 600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1557 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 598) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 597) := (Or.elim (step1483 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step54 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21795 (v : Nat → Prop) (input : SourceCNF v) : v 358 ∨ v 359 ∨ v 360 ∨ v 598 ∨ v 599 ∨ v 600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 358) := fun z => denied (Or.inl z)
  have h1 : (¬ v 359) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 360) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 598) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 599) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 600) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 597) := (Or.elim (step21731 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step54 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21796 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 139) ∨ v 497 ∨ v 498 ∨ v 500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 139 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 497) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 498) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 499) := (Or.elim (step209 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step44 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21797 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 299) ∨ v 497 ∨ v 498 ∨ v 500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 299 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 497) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 498) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 499) := (Or.elim (step697 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step44 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21798 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 399) ∨ v 497 ∨ v 498 ∨ v 500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 399 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 497) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 498) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 499) := (Or.elim (step993 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step44 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21799 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 467) ∨ v 497 ∨ v 498 ∨ v 500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 467 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 497) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 498) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 499) := (Or.elim (step1153 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step44 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21800 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 479) ∨ v 497 ∨ v 498 ∨ v 500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 479 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 497) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 498) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 499) := (Or.elim (step1185 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step44 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21801 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1199) ∨ v 497 ∨ v 498 ∨ v 500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1199 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 497) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 498) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 499) := (Or.elim (step1245 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step44 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21802 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1299) ∨ v 497 ∨ v 498 ∨ v 500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1299 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 497) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 498) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 500) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 499) := (Or.elim (step1249 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step44 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21803 (v : Nat → Prop) (input : SourceCNF v) : v 173 ∨ v 174 ∨ v 176 ∨ v 497 ∨ v 498 ∨ v 500 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 173) := fun z => denied (Or.inl z)
  have h1 : (¬ v 174) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 176) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 497) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 498) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 500) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 499 := (Or.elim (step44 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21330 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step21805 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 256) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 256 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step590 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21806 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 288) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 288 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step658 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21807 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 360) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 360 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step894 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21808 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 384) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 384 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step934 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21809 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 476) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 476 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1170 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21810 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 500) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 500 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1186 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21811 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 504) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 504 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1190 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21812 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 520) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 520 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1194 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21813 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 544) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 544 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1198 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21814 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 600) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 600 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1202 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21815 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 640) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 640 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1206 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21816 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 676) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 676 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1210 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21817 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 800) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 800 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1214 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21818 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 900) ∨ v 477 ∨ v 478 ∨ v 479 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 900 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 477) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 478) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 480) := (Or.elim (step1218 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step43 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))
end Pair154Certificate
