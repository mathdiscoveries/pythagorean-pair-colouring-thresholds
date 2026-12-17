/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part484

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21546 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 883) ∨ v 813 ∨ v 814 ∨ v 816 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 883 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 813) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 816) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 815) := (Or.elim (step1885 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step72 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21547 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1019) ∨ v 813 ∨ v 814 ∨ v 816 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1019 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 813) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 816) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 815) := (Or.elim (step1889 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step72 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21548 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1087) ∨ v 813 ∨ v 814 ∨ v 816 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1087 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 813) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 816) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 815) := (Or.elim (step1893 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step72 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21549 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1299) ∨ v 813 ∨ v 814 ∨ v 816 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1299 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 813) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 816) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 815) := (Or.elim (step1897 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step72 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21550 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1359) ∨ v 813 ∨ v 814 ∨ v 816 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1359 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 813) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 816) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 815) := (Or.elim (step1901 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step72 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21551 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 144) ∨ v 337 ∨ v 338 ∨ v 339 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 144 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 337) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 338) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 339) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 340) := (Or.elim (step234 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step27 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21553 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 204) ∨ v 337 ∨ v 338 ∨ v 339 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 204 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 337) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 338) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 339) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 340) := (Or.elim (step430 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step27 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21554 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 300) ∨ v 337 ∨ v 338 ∨ v 339 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 300 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 337) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 338) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 339) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 340) := (Or.elim (step690 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step27 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21555 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 308) ∨ v 337 ∨ v 338 ∨ v 339 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 308 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 337) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 338) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 339) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 340) := (Or.elim (step714 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step27 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21556 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 336) ∨ v 337 ∨ v 338 ∨ v 339 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 336 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 337) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 338) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 339) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 340) := (Or.elim (step790 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step27 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21557 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 528) ∨ v 337 ∨ v 338 ∨ v 339 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 528 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 337) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 338) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 339) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 340 := (Or.elim (step27 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step838 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21558 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 816) ∨ v 337 ∨ v 338 ∨ v 339 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 816 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 337) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 338) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 339) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 340) := (Or.elim (step842 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step27 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21559 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 884) ∨ v 337 ∨ v 338 ∨ v 339 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 884 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 337) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 338) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 339) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 340) := (Or.elim (step846 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step27 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21560 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 528) ∨ v 893 ∨ v 894 ∨ v 895 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 528 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 893) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 894) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 895) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 896) := (Or.elim (step1310 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step79 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21561 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 672) ∨ v 893 ∨ v 894 ∨ v 895 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 672 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 893) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 894) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 895) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 896) := (Or.elim (step1618 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step79 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21562 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1040) ∨ v 893 ∨ v 894 ∨ v 895 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1040 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 893) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 894) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 895) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 896) := (Or.elim (step1986 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step79 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21563 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1120) ∨ v 893 ∨ v 894 ∨ v 895 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1120 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 893) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 894) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 895) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 896) := (Or.elim (step1990 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step79 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21564 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1220) ∨ v 893 ∨ v 894 ∨ v 895 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1220 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 893) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 894) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 895) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 896) := (Or.elim (step1994 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step79 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21565 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1440) ∨ v 893 ∨ v 894 ∨ v 895 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1440 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 893) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 894) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 895) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 896) := (Or.elim (step1998 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step79 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21566 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1680) ∨ v 893 ∨ v 894 ∨ v 895 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1680 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 893) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 894) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 895) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 896) := (Or.elim (step2002 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step79 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21567 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1904) ∨ v 893 ∨ v 894 ∨ v 895 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1904 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 893) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 894) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 895) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 896) := (Or.elim (step2006 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step79 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21568 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 362) ∨ v 1245 ∨ v 1247 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 362 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1245) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1247) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1246) := (Or.elim (step916 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step104 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21569 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 478) ∨ v 1245 ∨ v 1247 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 478 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1245) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1247) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1246) := (Or.elim (step1228 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step104 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21570 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 934) ∨ v 1245 ∨ v 1247 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 934 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1245) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1247) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1246) := (Or.elim (step2064 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step104 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
