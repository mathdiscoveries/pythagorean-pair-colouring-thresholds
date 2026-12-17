/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part500

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21943 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 719) ∨ v 297 ∨ v 298 ∨ v 300 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 719 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 300) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 299) := (Or.elim (step701 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step22 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21944 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 779) ∨ v 297 ∨ v 298 ∨ v 300 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 779 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 300) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 299) := (Or.elim (step705 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step22 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21945 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1231) ∨ v 297 ∨ v 298 ∨ v 300 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1231 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 300) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 299) := (Or.elim (step709 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step22 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21946 (v : Nat → Prop) (input : SourceCNF v) : v 288 ∨ v 285 ∨ v 286 ∨ v 297 ∨ v 298 ∨ v 300 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 288) := fun z => denied (Or.inl z)
  have h1 : (¬ v 285) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 286) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 297) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 298) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 300) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 299) := (Or.elim (step21629 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step22 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21947 (v : Nat → Prop) (input : SourceCNF v) : v 500 ∨ v 297 ∨ v 298 ∨ v 300 ∨ v 497 ∨ v 498 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 500) := fun z => denied (Or.inl z)
  have h1 : (¬ v 297) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 298) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 300) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 497) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 498) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 299 := (Or.elim (step22 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21797 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step21948 (v : Nat → Prop) (input : SourceCNF v) : v 178 ∨ v 177 ∨ v 180 ∨ v 297 ∨ v 298 ∨ v 300 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 178) := fun z => denied (Or.inl z)
  have h1 : (¬ v 177) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 180) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 297) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 298) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 300) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 299 := (Or.elim (step22 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step21842 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step21949 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 333) ∨ v 446 ∨ v 447 ∨ v 448 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 333 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 446) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 447) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 448) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 445) := (Or.elim (step799 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step39 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21950 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 517) ∨ v 446 ∨ v 447 ∨ v 448 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 517 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 446) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 447) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 448) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 445) := (Or.elim (step1119 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step39 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21951 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 557) ∨ v 446 ∨ v 447 ∨ v 448 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 557 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 446) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 447) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 448) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 445) := (Or.elim (step1123 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step39 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21952 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 717) ∨ v 446 ∨ v 447 ∨ v 448 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 717 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 446) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 447) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 448) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 445) := (Or.elim (step1127 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step39 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21953 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 837) ∨ v 446 ∨ v 447 ∨ v 448 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 837 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 446) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 447) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 448) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 445) := (Or.elim (step1131 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step39 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21954 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1533) ∨ v 446 ∨ v 447 ∨ v 448 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1533 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 446) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 447) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 448) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 445) := (Or.elim (step1135 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step39 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21955 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1597) ∨ v 446 ∨ v 447 ∨ v 448 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1597 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 446) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 447) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 448) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 445) := (Or.elim (step1139 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step39 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21956 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1817) ∨ v 446 ∨ v 447 ∨ v 448 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1817 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 446) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 447) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 448) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 445) := (Or.elim (step1143 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step39 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21957 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 155) ∨ v 141 ∨ v 142 ∨ v 144 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 155 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 141) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 142) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 144) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 143) := (Or.elim (step213 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step4 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21958 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 191) ∨ v 141 ∨ v 142 ∨ v 144 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 191 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 141) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 142) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 144) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 143) := (Or.elim (step221 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step4 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21959 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 239) ∨ v 141 ∨ v 142 ∨ v 144 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 239 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 141) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 142) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 144) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 143) := (Or.elim (step225 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step4 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21960 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 307) ∨ v 141 ∨ v 142 ∨ v 144 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 307 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 141) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 142) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 144) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 143) := (Or.elim (step229 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step4 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21961 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 339) ∨ v 141 ∨ v 142 ∨ v 144 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 339 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 141) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 142) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 144) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 143 := (Or.elim (step4 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step233 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21962 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 419) ∨ v 141 ∨ v 142 ∨ v 144 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 419 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 141) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 142) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 144) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 143) := (Or.elim (step237 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step4 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21963 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 639) ∨ v 141 ∨ v 142 ∨ v 144 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 639 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 141) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 142) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 144) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 143) := (Or.elim (step241 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step4 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21964 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1299) ∨ v 141 ∨ v 142 ∨ v 144 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1299 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 141) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 142) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 144) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 143) := (Or.elim (step245 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step4 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21965 (v : Nat → Prop) (input : SourceCNF v) : v 178 ∨ v 141 ∨ v 142 ∨ v 144 ∨ v 177 ∨ v 180 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 178) := fun z => denied (Or.inl z)
  have h1 : (¬ v 141) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 142) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 144) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 177) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 180) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 143) := (Or.elim (step21839 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step4 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21966 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 189) ∨ v 558 ∨ v 559 ∨ v 560 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 189 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 558) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 559) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 560) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 557) := (Or.elim (step403 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step51 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
