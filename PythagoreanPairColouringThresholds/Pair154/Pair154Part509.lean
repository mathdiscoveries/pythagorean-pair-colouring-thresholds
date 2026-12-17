/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part508

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22138 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 319) ∨ v 765 ∨ v 766 ∨ v 768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 319 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 766) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 767) := (Or.elim (step769 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step68 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22139 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 575) ∨ v 765 ∨ v 766 ∨ v 768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 575 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 766) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 767) := (Or.elim (step1425 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step68 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22140 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 799) ∨ v 765 ∨ v 766 ∨ v 768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 799 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 766) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 767) := (Or.elim (step1781 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step68 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22141 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 831) ∨ v 765 ∨ v 766 ∨ v 768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 831 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 766) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 767) := (Or.elim (step1785 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step68 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22142 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 879) ∨ v 765 ∨ v 766 ∨ v 768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 879 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 766) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 767) := (Or.elim (step1789 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step68 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22143 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 959) ∨ v 765 ∨ v 766 ∨ v 768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 959 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 766) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 767) := (Or.elim (step1793 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step68 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22144 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1279) ∨ v 765 ∨ v 766 ∨ v 768 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1279 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 766) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 768) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 767) := (Or.elim (step1797 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step68 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22145 (v : Nat → Prop) (input : SourceCNF v) : v 1629 ∨ v 765 ∨ v 766 ∨ v 768 ∨ v 1630 ∨ v 1632 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1629) := fun z => denied (Or.inl z)
  have h1 : (¬ v 765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 766) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 768) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1630) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1632) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 767 := (Or.elim (step68 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21739 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22146 (v : Nat → Prop) (input : SourceCNF v) : v 1438 ∨ v 765 ∨ v 766 ∨ v 768 ∨ v 1437 ∨ v 1440 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1438) := fun z => denied (Or.inl z)
  have h1 : (¬ v 765) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 766) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 768) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1437) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1440) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 767) := (Or.elim (step21914 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step68 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22147 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 479) ∨ v 897 ∨ v 898 ∨ v 900 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 479 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 897) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 900) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 899 := (Or.elim (step80 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1217 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step22148 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 539) ∨ v 897 ∨ v 898 ∨ v 900 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 539 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 897) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 900) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 899) := (Or.elim (step1341 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step80 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22149 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 559) ∨ v 897 ∨ v 898 ∨ v 900 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 559 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 897) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 900) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 899) := (Or.elim (step1381 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step80 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22150 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 719) ∨ v 897 ∨ v 898 ∨ v 900 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 719 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 897) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 900) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 899) := (Or.elim (step1713 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step80 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22151 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 863) ∨ v 897 ∨ v 898 ∨ v 900 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 863 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 897) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 900) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 899) := (Or.elim (step1945 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step80 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22152 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1019) ∨ v 897 ∨ v 898 ∨ v 900 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1019 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 897) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 900) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 899) := (Or.elim (step2009 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step80 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22154 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1087) ∨ v 897 ∨ v 898 ∨ v 900 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1087 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 897) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 900) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 899) := (Or.elim (step2017 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step80 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22155 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1199) ∨ v 897 ∨ v 898 ∨ v 900 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1199 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 897) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 900) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 899) := (Or.elim (step2021 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step80 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22156 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1499) ∨ v 897 ∨ v 898 ∨ v 900 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1499 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 897) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 900) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 899) := (Or.elim (step2025 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step80 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22157 (v : Nat → Prop) (input : SourceCNF v) : v 250 ∨ v 249 ∨ v 252 ∨ v 897 ∨ v 898 ∨ v 900 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 250) := fun z => denied (Or.inl z)
  have h1 : (¬ v 249) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 252) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 897) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 898) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 900) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 899) := (Or.elim (step21937 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step80 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22158 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 190) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 190 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step412 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22159 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 298) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 298 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step704 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22160 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 394) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 394 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step980 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22161 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 466) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 466 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step1160 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22162 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 622) ∨ v 777 ∨ v 779 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 622 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 779) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 778) := (Or.elim (step1508 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step69 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
