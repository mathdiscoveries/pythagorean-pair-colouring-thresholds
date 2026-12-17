/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part491

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21722 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 497) ∨ v 466 ∨ v 467 ∨ v 468 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 497 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 466) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 467) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 468) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 465) := (Or.elim (step1151 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step41 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21723 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 621) ∨ v 466 ∨ v 467 ∨ v 468 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 621 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 466) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 467) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 468) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 465) := (Or.elim (step1155 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step41 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21724 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 777) ∨ v 466 ∨ v 467 ∨ v 468 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 777 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 466) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 467) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 468) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 465) := (Or.elim (step1159 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step41 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21725 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 957) ∨ v 466 ∨ v 467 ∨ v 468 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 957 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 466) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 467) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 468) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 465) := (Or.elim (step1163 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step41 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21726 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 189) ∨ v 358 ∨ v 359 ∨ v 360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 189 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 358) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 359) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 357) := (Or.elim (step395 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step30 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21727 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 221) ∨ v 358 ∨ v 359 ∨ v 360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 221 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 358) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 359) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 357) := (Or.elim (step479 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step30 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21728 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 285) ∨ v 358 ∨ v 359 ∨ v 360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 285 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 358) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 359) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 357) := (Or.elim (step647 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step30 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21729 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 405) ∨ v 358 ∨ v 359 ∨ v 360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 405 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 358) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 359) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 357) := (Or.elim (step887 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step30 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21730 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 477) ∨ v 358 ∨ v 359 ∨ v 360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 477 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 358) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 359) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 357) := (Or.elim (step891 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step30 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21731 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 597) ∨ v 358 ∨ v 359 ∨ v 360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 597 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 358) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 359) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 357) := (Or.elim (step895 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step30 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21732 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 933) ∨ v 358 ∨ v 359 ∨ v 360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 933 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 358) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 359) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 357) := (Or.elim (step903 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step30 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21733 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1597) ∨ v 358 ∨ v 359 ∨ v 360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1597 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 358) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 359) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 357) := (Or.elim (step907 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step30 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21734 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1637) ∨ v 358 ∨ v 359 ∨ v 360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1637 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 358) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 359) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 357) := (Or.elim (step911 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step30 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21735 (v : Nat → Prop) (input : SourceCNF v) : v 862 ∨ v 358 ∨ v 359 ∨ v 360 ∨ v 863 ∨ v 864 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 862) := fun z => denied (Or.inl z)
  have h1 : (¬ v 358) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 359) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 360) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 863) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 864) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 357) := (Or.elim (step21642 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step30 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21736 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 475) ∨ v 1629 ∨ v 1630 ∨ v 1632 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 475 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1629) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1630) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1632) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1631) := (Or.elim (step1177 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step129 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21737 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 579) ∨ v 1629 ∨ v 1630 ∨ v 1632 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 579 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1629) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1630) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1632) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1631) := (Or.elim (step1465 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step129 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21738 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 679) ∨ v 1629 ∨ v 1630 ∨ v 1632 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 679 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1629) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1630) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1632) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1631) := (Or.elim (step1653 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step129 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21739 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 767) ∨ v 1629 ∨ v 1630 ∨ v 1632 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 767 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1629) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1630) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1632) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1631) := (Or.elim (step1805 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step129 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21740 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1223) ∨ v 1629 ∨ v 1630 ∨ v 1632 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1223 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1629) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1630) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1632) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1631) := (Or.elim (step2369 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step129 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21741 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1439) ∨ v 1629 ∨ v 1630 ∨ v 1632 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1439 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1629) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1630) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1632) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1631) := (Or.elim (step2565 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step129 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21742 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1699) ∨ v 1629 ∨ v 1630 ∨ v 1632 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1699 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1629) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1630) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1632) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1631) := (Or.elim (step2673 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step129 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21743 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1767) ∨ v 1629 ∨ v 1630 ∨ v 1632 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1767 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1629) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1630) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1632) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1631) := (Or.elim (step2677 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step129 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21744 (v : Nat → Prop) (input : SourceCNF v) : v 2037 ∨ v 1629 ∨ v 1630 ∨ v 1632 ∨ v 2038 ∨ v 2040 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 2037) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1629) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1630) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1632) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 2038) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 2040) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1631) := (Or.elim (step21492 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step129 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21745 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 288) ∨ v 537 ∨ v 538 ∨ v 539 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 288 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 537) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 538) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 539) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 540) := (Or.elim (step662 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step49 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))
end Pair154Certificate
