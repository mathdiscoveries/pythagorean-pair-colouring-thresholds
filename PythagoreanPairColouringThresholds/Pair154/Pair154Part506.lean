/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part505

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22066 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 419) ∨ v 621 ∨ v 622 ∨ v 624 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 419 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 623) := (Or.elim (step7866 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22067 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 467) ∨ v 621 ∨ v 622 ∨ v 624 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 467 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 623) := (Or.elim (step1157 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22068 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 575) ∨ v 621 ∨ v 622 ∨ v 624 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 575 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 623) := (Or.elim (step1413 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22069 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 675) ∨ v 621 ∨ v 622 ∨ v 624 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 675 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 623) := (Or.elim (step1505 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22070 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 779) ∨ v 621 ∨ v 622 ∨ v 624 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 779 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 623) := (Or.elim (step1509 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22071 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 831) ∨ v 621 ∨ v 622 ∨ v 624 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 831 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 623) := (Or.elim (step1517 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22072 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1039) ∨ v 621 ∨ v 622 ∨ v 624 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1039 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 623 := (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1521 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step22073 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1279) ∨ v 621 ∨ v 622 ∨ v 624 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1279 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 623) := (Or.elim (step1525 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22074 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1819) ∨ v 621 ∨ v 622 ∨ v 624 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1819 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 623) := (Or.elim (step1529 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22075 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1923) ∨ v 621 ∨ v 622 ∨ v 624 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1923 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 623) := (Or.elim (step1533 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22076 (v : Nat → Prop) (input : SourceCNF v) : v 817 ∨ v 621 ∨ v 622 ∨ v 624 ∨ v 818 ∨ v 820 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 817) := fun z => denied (Or.inl z)
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 818) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 820) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 623) := (Or.elim (step21205 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22077 (v : Nat → Prop) (input : SourceCNF v) : v 1980 ∨ v 621 ∨ v 622 ∨ v 624 ∨ v 1977 ∨ v 1978 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1980) := fun z => denied (Or.inl z)
  have h1 : (¬ v 621) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1977) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1978) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 623) := (Or.elim (step21345 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22078 (v : Nat → Prop) (input : SourceCNF v) : v 260 ∨ v 257 ∨ v 258 ∨ v 621 ∨ v 622 ∨ v 624 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 260) := fun z => denied (Or.inl z)
  have h1 : (¬ v 257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 258) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 621) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 622) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 624) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 623) := (Or.elim (step21989 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step56 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22079 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 237) ∨ v 698 ∨ v 699 ∨ v 700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 237 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 698) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 699) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 697) := (Or.elim (step539 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step62 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22080 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 417) ∨ v 698 ∨ v 699 ∨ v 700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 417 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 698) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 699) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 697) := (Or.elim (step1063 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step62 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22081 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 669) ∨ v 698 ∨ v 699 ∨ v 700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 669 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 698) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 699) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 697) := (Or.elim (step1603 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step62 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22082 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 737) ∨ v 698 ∨ v 699 ∨ v 700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 737 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 698) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 699) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 697) := (Or.elim (step1659 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step62 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22083 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1677) ∨ v 698 ∨ v 699 ∨ v 700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1677 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 698) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 699) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 697 := (Or.elim (step62 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1667 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step22084 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1817) ∨ v 698 ∨ v 699 ∨ v 700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1817 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 698) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 699) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 700) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 697) := (Or.elim (step1671 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step62 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22085 (v : Nat → Prop) (input : SourceCNF v) : v 1152 ∨ v 698 ∨ v 699 ∨ v 700 ∨ v 1150 ∨ v 1151 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1152) := fun z => denied (Or.inl z)
  have h1 : (¬ v 698) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 699) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 700) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1150) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1151) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 697) := (Or.elim (step21888 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step62 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22086 (v : Nat → Prop) (input : SourceCNF v) : v 558 ∨ v 559 ∨ v 560 ∨ v 698 ∨ v 699 ∨ v 700 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 558) := fun z => denied (Or.inl z)
  have h1 : (¬ v 559) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 698) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 699) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 700) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 697) := (Or.elim (step21969 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step62 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22087 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 139) ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 139 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 335) := (Or.elim (step197 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22088 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 319) ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 319 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 335) := (Or.elim (step749 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22089 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 339) ∨ v 333 ∨ v 334 ∨ v 336 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 339 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 333) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 334) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 336) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 335) := (Or.elim (step789 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step26 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
