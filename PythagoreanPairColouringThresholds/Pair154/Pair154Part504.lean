/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part503

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22015 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 768) ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 768 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 797) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 800) := (Or.elim (step1782 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step71 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22016 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 820) ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 820 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 797) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 800) := (Or.elim (step1858 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step71 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22017 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 840) ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 840 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 797) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 800) := (Or.elim (step1862 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step71 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22018 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1000) ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1000 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 797) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 800) := (Or.elim (step1866 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step71 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22019 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1160) ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1160 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 797) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 800) := (Or.elim (step1870 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step71 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22020 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1500) ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1500 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 797) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 800 := (Or.elim (step71 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step1874 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step22021 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1700) ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1700 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 797) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 800) := (Or.elim (step1878 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step71 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22022 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1920) ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1920 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 797) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 800) := (Or.elim (step1882 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step71 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22023 (v : Nat → Prop) (input : SourceCNF v) : v 477 ∨ v 478 ∨ v 479 ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 477) := fun z => denied (Or.inl z)
  have h1 : (¬ v 478) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 479) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 797) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 800) := (Or.elim (step21817 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step71 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22024 (v : Nat → Prop) (input : SourceCNF v) : v 639 ∨ v 637 ∨ v 638 ∨ v 797 ∨ v 798 ∨ v 799 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 639) := fun z => denied (Or.inl z)
  have h1 : (¬ v 637) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 638) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 797) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 798) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 799) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 800) := (Or.elim (step21830 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step71 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step22025 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 358) ∨ v 1597 ∨ v 1599 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 358 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1597) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1598) := (Or.elim (step908 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step128 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22026 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 446) ∨ v 1597 ∨ v 1599 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 446 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1597) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1598) := (Or.elim (step1140 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step128 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22027 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 778) ∨ v 1597 ∨ v 1599 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 778 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1597) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1598) := (Or.elim (step1824 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step128 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22028 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 958) ∨ v 1597 ∨ v 1599 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 958 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1597) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1598) := (Or.elim (step2116 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step128 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22029 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1198) ∨ v 1597 ∨ v 1599 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1198 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1597) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1598) := (Or.elim (step2348 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step128 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22030 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1278) ∨ v 1597 ∨ v 1599 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1278 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1597) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1598) := (Or.elim (step2436 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step128 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22031 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1638) ∨ v 1597 ∨ v 1599 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1638 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1597) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1598) := (Or.elim (step2656 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step128 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22032 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1678) ∨ v 1597 ∨ v 1599 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1678 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1597) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1598) := (Or.elim (step2660 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step128 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22034 (v : Nat → Prop) (input : SourceCNF v) : v 1533 ∨ v 1535 ∨ v 1536 ∨ v 1597 ∨ v 1599 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1533) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1535) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1536) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1597) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1599) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1598) := (Or.elim (step21653 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step128 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22035 (v : Nat → Prop) (input : SourceCNF v) : v 2000 ∨ v 1597 ∨ v 1599 ∨ v 1600 ∨ v 1997 ∨ v 1999 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 2000) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1597) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1599) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1997) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1999) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1598) := (Or.elim (step21661 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step128 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22036 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 189) ∨ v 754 ∨ v 755 ∨ v 756 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 189 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 754) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 755) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 756) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 753) := (Or.elim (step407 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step67 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22037 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 717) ∨ v 754 ∨ v 755 ∨ v 756 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 717 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 754) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 755) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 756) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 753) := (Or.elim (step1699 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step67 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22038 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 777) ∨ v 754 ∨ v 755 ∨ v 756 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 777 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 754) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 755) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 756) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 753) := (Or.elim (step1759 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step67 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22039 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1005) ∨ v 754 ∨ v 755 ∨ v 756 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1005 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 754) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 755) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 756) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 753) := (Or.elim (step1763 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step67 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
