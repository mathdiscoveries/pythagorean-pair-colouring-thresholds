/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part478

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21386 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1403) ∨ v 1869 ∨ v 1870 ∨ v 1872 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1403 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1869) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1870) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1872) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1871) := (Or.elim (step2513 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step143 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21387 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1727) ∨ v 1869 ∨ v 1870 ∨ v 1872 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1727 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1869) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1870) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1872) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1871) := (Or.elim (step2717 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step143 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21388 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1999) ∨ v 1869 ∨ v 1870 ∨ v 1872 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1999 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1869) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1870) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1872) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1871) := (Or.elim (step2753 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step143 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21389 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 2027) ∨ v 1869 ∨ v 1870 ∨ v 1872 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 2027 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1869) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1870) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1872) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1871) := (Or.elim (step2757 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step143 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21390 (v : Nat → Prop) (input : SourceCNF v) : v 1972 ∨ v 1869 ∨ v 1870 ∨ v 1872 ∨ v 1969 ∨ v 1970 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1972) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1869) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1870) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1872) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1969) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1970) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1871) := (Or.elim (step21369 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (h0 tail))))))))
  exact (Or.elim (step143 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21391 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 957) ∨ v 1458 ∨ v 1459 ∨ v 1460 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 957 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1458) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1459) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1460) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1457) := (Or.elim (step2111 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step119 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21392 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1097) ∨ v 1458 ∨ v 1459 ∨ v 1460 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1097 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1458) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1459) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1460) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1457) := (Or.elim (step2259 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step119 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21393 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1425) ∨ v 1458 ∨ v 1459 ∨ v 1460 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1425 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1458) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1459) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1460) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1457) := (Or.elim (step2535 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step119 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21394 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1453) ∨ v 1458 ∨ v 1459 ∨ v 1460 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1453 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1458) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1459) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1460) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1457 := (Or.elim (step119 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2587 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21395 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 204) ∨ v 1737 ∨ v 1738 ∨ v 1739 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 204 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1738) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1739) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1740) := (Or.elim (step442 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step136 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21396 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 288) ∨ v 1737 ∨ v 1738 ∨ v 1739 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 288 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1738) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1739) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1740) := (Or.elim (step686 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step136 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21397 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 928) ∨ v 1737 ∨ v 1738 ∨ v 1739 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 928 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1738) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1739) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1740) := (Or.elim (step2054 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step136 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21398 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1200) ∨ v 1737 ∨ v 1738 ∨ v 1739 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1200 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1738) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1739) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1740) := (Or.elim (step2354 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step136 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21399 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1232) ∨ v 1737 ∨ v 1738 ∨ v 1739 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1232 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1738) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1739) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1740 := (Or.elim (step136 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step2386 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21400 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1260) ∨ v 1737 ∨ v 1738 ∨ v 1739 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1260 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1738) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1739) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1740) := (Or.elim (step2422 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step136 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21401 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1392) ∨ v 1737 ∨ v 1738 ∨ v 1739 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1392 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1738) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1739) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1740) := (Or.elim (step2502 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step136 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21402 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1716) ∨ v 1737 ∨ v 1738 ∨ v 1739 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1716 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1737) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1738) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1739) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1740) := (Or.elim (step2706 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step136 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21405 (v : Nat → Prop) (input : SourceCNF v) : v 1726 ∨ v 1725 ∨ v 1727 ∨ v 1737 ∨ v 1738 ∨ v 1739 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1726) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1725) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1727) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1737) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1738) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1739) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1740) := (Or.elim (step21379 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step136 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21406 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 132) ∨ v 217 ∨ v 218 ∨ v 219 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 132 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 217) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 218) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 219) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 220) := (Or.elim (step182 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step14 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21407 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 176) ∨ v 217 ∨ v 218 ∨ v 219 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 176 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 217) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 218) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 219) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 220) := (Or.elim (step322 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step14 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21408 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 192) ∨ v 217 ∨ v 218 ∨ v 219 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 192 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 217) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 218) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 219) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 220) := (Or.elim (step382 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step14 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21409 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 528) ∨ v 217 ∨ v 218 ∨ v 219 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 528 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 217) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 218) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 219) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 220) := (Or.elim (step462 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step14 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21410 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1200) ∨ v 217 ∨ v 218 ∨ v 219 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1200 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 217) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 218) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 219) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 220) := (Or.elim (step466 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step14 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21411 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1220) ∨ v 217 ∨ v 218 ∨ v 219 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1220 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 217) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 218) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 219) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 220) := (Or.elim (step470 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step14 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))
end Pair154Certificate
