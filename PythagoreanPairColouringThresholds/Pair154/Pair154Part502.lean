/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part501

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21967 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 333) ∨ v 558 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 333 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 558) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 557) := (Or.elim (step811 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step51 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21968 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 417) ∨ v 558 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 417 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 558) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 557) := (Or.elim (step1055 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step51 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21969 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 697) ∨ v 558 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 697 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 558) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 557) := (Or.elim (step1371 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step51 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21970 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 881) ∨ v 558 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 881 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 558) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 557) := (Or.elim (step1375 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step51 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21971 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 897) ∨ v 558 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 897 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 558) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 557 := (Or.elim (step51 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step1379 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21972 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1341) ∨ v 558 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1341 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 558) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 557) := (Or.elim (step1387 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step51 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21973 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1453) ∨ v 558 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1453 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 558) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 557) := (Or.elim (step1391 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step51 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21974 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1997) ∨ v 558 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1997 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 558) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 557) := (Or.elim (step1399 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step51 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21975 (v : Nat → Prop) (input : SourceCNF v) : v 1059 ∨ v 558 ∨ v 559 ∨ v 560 ∨ v 1058 ∨ v 1060 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1059) := fun z => denied (Or.inl z)
  have h1 : (¬ v 558) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1058) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1060) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 557) := (Or.elim (step21091 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step51 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21976 (v : Nat → Prop) (input : SourceCNF v) : v 203 ∨ v 202 ∨ v 204 ∨ v 558 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 203) := fun z => denied (Or.inl z)
  have h1 : (¬ v 202) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 204) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 558) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 557) := (Or.elim (step21372 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step51 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21977 (v : Nat → Prop) (input : SourceCNF v) : v 1920 ∨ v 558 ∨ v 559 ∨ v 560 ∨ v 1918 ∨ v 1919 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1920) := fun z => denied (Or.inl z)
  have h1 : (¬ v 558) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1918) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1919) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 557) := (Or.elim (step21681 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step51 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21978 (v : Nat → Prop) (input : SourceCNF v) : v 448 ∨ v 446 ∨ v 447 ∨ v 558 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 448) := fun z => denied (Or.inl z)
  have h1 : (¬ v 446) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 447) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 558) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 557) := (Or.elim (step21951 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step51 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21979 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 142) ∨ v 153 ∨ v 155 ∨ v 156 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 142 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 153) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 155) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 156) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 154) := (Or.elim (step212 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step5 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21980 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 206) ∨ v 153 ∨ v 155 ∨ v 156 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 206 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 153) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 155) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 156) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 154) := (Or.elim (step248 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step5 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21981 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 258) ∨ v 153 ∨ v 155 ∨ v 156 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 258 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 153) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 155) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 156) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 154) := (Or.elim (step252 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step5 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21982 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 318) ∨ v 153 ∨ v 155 ∨ v 156 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 318 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 153) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 155) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 156) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 154) := (Or.elim (step256 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step5 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21983 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1006) ∨ v 153 ∨ v 155 ∨ v 156 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1006 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 153) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 155) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 156) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 154 := (Or.elim (step5 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step260 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21984 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1018) ∨ v 153 ∨ v 155 ∨ v 156 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1018 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 153) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 155) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 156) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 154) := (Or.elim (step264 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step5 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21985 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 155) ∨ v 257 ∨ v 258 ∨ v 260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 155 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 258) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 259) := (Or.elim (step253 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step19 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21986 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 207) ∨ v 257 ∨ v 258 ∨ v 260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 207 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 258) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 259) := (Or.elim (step445 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step19 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21987 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 223) ∨ v 257 ∨ v 258 ∨ v 260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 223 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 258) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 259) := (Or.elim (step473 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step19 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21988 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 239) ∨ v 257 ∨ v 258 ∨ v 260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 239 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 258) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 259) := (Or.elim (step509 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step19 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21989 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 623) ∨ v 257 ∨ v 258 ∨ v 260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 623 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 258) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 259) := (Or.elim (step613 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step19 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21990 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 675) ∨ v 257 ∨ v 258 ∨ v 260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 675 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 258) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 260) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 259) := (Or.elim (step617 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step19 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
