/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part510

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step22188 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 207) ∨ v 1357 ∨ v 1358 ∨ v 1360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 207 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1357) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1359) := (Or.elim (step457 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step111 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22189 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 575) ∨ v 1357 ∨ v 1358 ∨ v 1360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 575 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1357) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1359) := (Or.elim (step1445 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step111 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22190 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 639) ∨ v 1357 ∨ v 1358 ∨ v 1360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 639 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1357) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1359) := (Or.elim (step1561 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step111 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22191 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 755) ∨ v 1357 ∨ v 1358 ∨ v 1360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 755 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1357) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1359) := (Or.elim (step1777 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step111 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22192 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1087) ∨ v 1357 ∨ v 1358 ∨ v 1360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1087 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1357) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1359) := (Or.elim (step2237 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step111 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22193 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1199) ∨ v 1357 ∨ v 1358 ∨ v 1360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1199 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1357) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1359) := (Or.elim (step2341 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step111 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22194 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1231) ∨ v 1357 ∨ v 1358 ∨ v 1360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1231 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1357) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1359) := (Or.elim (step2377 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step111 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22195 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1343) ∨ v 1357 ∨ v 1358 ∨ v 1360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1343 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1357) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1359) := (Or.elim (step2453 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step111 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22196 (v : Nat → Prop) (input : SourceCNF v) : v 1972 ∨ v 1357 ∨ v 1358 ∨ v 1360 ∨ v 1969 ∨ v 1970 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1972) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1357) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1969) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1970) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1359 := (Or.elim (step111 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21366 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step22197 (v : Nat → Prop) (input : SourceCNF v) : v 1428 ∨ v 1357 ∨ v 1358 ∨ v 1360 ∨ v 1425 ∨ v 1426 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1428) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1357) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1425) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1426) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1359) := (Or.elim (step21473 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step111 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22198 (v : Nat → Prop) (input : SourceCNF v) : v 816 ∨ v 813 ∨ v 814 ∨ v 1357 ∨ v 1358 ∨ v 1360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 816) := fun z => denied (Or.inl z)
  have h1 : (¬ v 813) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 814) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1357) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1359) := (Or.elim (step21550 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step111 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step22199 (v : Nat → Prop) (input : SourceCNF v) : v 1700 ∨ v 1357 ∨ v 1358 ∨ v 1360 ∨ v 1697 ∨ v 1698 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1700) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1357) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1697) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1698) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 1359 := (Or.elim (step111 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step21871 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))

theorem step22200 (v : Nat → Prop) (input : SourceCNF v) : v 1018 ∨ v 1017 ∨ v 1020 ∨ v 1357 ∨ v 1358 ∨ v 1360 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1018) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1017) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1020) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1357) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1358) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1360) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1698) := (Or.elim (step5548 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (h5 tail))))))))))
  have u1 : (¬ v 1697) := (Or.elim (step3374 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (False.elim (h5 tail))))))))))
  exact (Or.elim (step17873 v input) (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (u0 tail))))))))))))))

theorem step22201 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 173) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 173 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step331 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22202 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 277) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 277 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step631 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22203 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 397) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 397 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step999 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22204 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 573) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 573 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step1427 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22205 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 717) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 717 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step1715 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22206 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 765) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 765 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step1791 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22207 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 997) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 997 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step2075 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22208 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1005) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1005 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step2079 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22209 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1037) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1037 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step2083 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22210 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1085) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1085 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step2087 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step22211 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1097) ∨ v 958 ∨ v 959 ∨ v 960 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1097 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 958) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 959) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 960) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 957) := (Or.elim (step2091 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step84 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
