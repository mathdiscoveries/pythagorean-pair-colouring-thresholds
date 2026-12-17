/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part485

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21571 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1150) ∨ v 1245 ∨ v 1247 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1150 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1245) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1247) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1246) := (Or.elim (step2292 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step104 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21572 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1298) ∨ v 1245 ∨ v 1247 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1298 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1245) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1247) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1246) := (Or.elim (step2392 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step104 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21573 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1558) ∨ v 1245 ∨ v 1247 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1558 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1245) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1247) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1246) := (Or.elim (step2396 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step104 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21574 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1638) ∨ v 1245 ∨ v 1247 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1638 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1245) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1247) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1246) := (Or.elim (step2400 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step104 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21575 (v : Nat → Prop) (input : SourceCNF v) : v 520 ∨ v 517 ∨ v 519 ∨ v 1245 ∨ v 1247 ∨ v 1248 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 520) := fun z => denied (Or.inl z)
  have h1 : (¬ v 517) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 519) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1245) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1247) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1246) := (Or.elim (step21289 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step104 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21576 (v : Nat → Prop) (input : SourceCNF v) : v 1661 ∨ v 1245 ∨ v 1247 ∨ v 1248 ∨ v 1663 ∨ v 1664 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1661) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1245) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1247) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1248) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1663) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1664) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1246 := (Or.elim (step104 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21355 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21577 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 260) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 260 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step622 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21578 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 308) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 308 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step726 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21579 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 576) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 576 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step1450 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21580 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 700) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 700 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step1670 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21581 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1008) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1008 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step2158 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21582 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1260) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1260 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step2418 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21583 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1344) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1344 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step2478 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21584 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1408) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1408 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step2526 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21585 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1600) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1600 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step2662 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21586 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1700) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1700 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step2690 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21587 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1776) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1776 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step2694 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21588 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1820) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1820 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step2698 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21589 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1904) ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1904 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1677) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1680) := (Or.elim (step2702 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step132 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21590 (v : Nat → Prop) (input : SourceCNF v) : v 611 ∨ v 609 ∨ v 610 ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 611) := fun z => denied (Or.inl z)
  have h1 : (¬ v 609) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 610) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1677) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1680 := (Or.elim (step132 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => tail))))))
  exact (Or.elim (step21430 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step21591 (v : Nat → Prop) (input : SourceCNF v) : v 893 ∨ v 894 ∨ v 895 ∨ v 1677 ∨ v 1678 ∨ v 1679 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 893) := fun z => denied (Or.inl z)
  have h1 : (¬ v 894) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 895) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1677) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1678) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1679) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1680 := (Or.elim (step132 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => tail))))))
  exact (Or.elim (step21566 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step21592 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 159) ∨ v 381 ∨ v 382 ∨ v 384 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 159 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 381) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 384) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 383) := (Or.elim (step285 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step32 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21593 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 287) ∨ v 381 ∨ v 382 ∨ v 384 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 287 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 381) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 384) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 383) := (Or.elim (step653 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step32 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21594 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 399) ∨ v 381 ∨ v 382 ∨ v 384 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 399 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 381) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 382) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 384) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 383) := (Or.elim (step925 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step32 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
