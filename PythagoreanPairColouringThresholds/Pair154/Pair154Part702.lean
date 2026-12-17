/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part701

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step27146 (v : Nat → Prop) (input : SourceCNF v) : v 1257 ∨ (¬ v 1006) ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1257) := fun z => denied (Or.inl z)
  have h1 : v 1006 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1259) := (Or.elim (step2409 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22130 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27147 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1054) ∨ v 1257 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1054 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1259) := (Or.elim (step2409 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22131 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27149 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1426) ∨ v 1257 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1426 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1259) := (Or.elim (step2409 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22134 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27150 (v : Nat → Prop) (input : SourceCNF v) : v 1257 ∨ v 1260 ∨ (¬ v 1678) := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1257) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1260) := fun z => denied (Or.inr (Or.inl z))
  have h2 : v 1678 := Classical.byContradiction (fun z => denied (Or.inr (Or.inr z)))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1259) := (Or.elim (step2409 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22135 v input) (fun z => (False.elim (z h2))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h1 tail))))))))

theorem step27151 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1738) ∨ v 1257 ∨ v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1738 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1257) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1260) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 1259) := (Or.elim (step2409 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22136 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27152 (v : Nat → Prop) (input : SourceCNF v) : v 777 ∨ (¬ v 190) ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 777) := fun z => denied (Or.inl z)
  have h1 : v 190 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22158 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27153 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 298) ∨ v 777 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 298 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22159 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27154 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 394) ∨ v 777 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 394 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22160 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27155 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 466) ∨ v 777 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 466 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22161 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27156 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 622) ∨ v 777 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 622 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22162 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27157 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 670) ∨ v 777 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 670 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22163 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27158 (v : Nat → Prop) (input : SourceCNF v) : v 777 ∨ (¬ v 718) ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 777) := fun z => denied (Or.inl z)
  have h1 : v 718 := Classical.byContradiction (fun z => denied (Or.inr (Or.inl z)))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22164 v input) (fun z => (False.elim (z h1))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27159 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 754) ∨ v 777 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 754 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22165 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27160 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 862) ∨ v 777 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 862 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22166 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27161 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1038) ∨ v 777 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1038 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22167 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27163 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1778) ∨ v 777 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1778 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22169 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27164 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1870) ∨ v 777 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1870 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22170 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step27165 (v : Nat → Prop) (input : SourceCNF v) : v 2027 ∨ v 777 ∨ v 780 ∨ v 2025 ∨ v 2028 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 2027) := fun z => denied (Or.inl z)
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 2025) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 2028) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22171 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h4 tail))))))))))))

theorem step27166 (v : Nat → Prop) (input : SourceCNF v) : v 416 ∨ v 413 ∨ v 415 ∨ v 777 ∨ v 780 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 416) := fun z => denied (Or.inl z)
  have h1 : (¬ v 413) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 415) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 777) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22172 v input) (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (False.elim (h4 tail))))))))))))

theorem step27167 (v : Nat → Prop) (input : SourceCNF v) : v 883 ∨ v 777 ∨ v 780 ∨ v 881 ∨ v 884 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 883) := fun z => denied (Or.inl z)
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 881) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 884) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22173 v input) (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (h0 tail))))))))))))

theorem step27168 (v : Nat → Prop) (input : SourceCNF v) : v 1599 ∨ v 777 ∨ v 780 ∨ v 1597 ∨ v 1600 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1599) := fun z => denied (Or.inl z)
  have h1 : (¬ v 777) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 780) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1597) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1600) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 779) := (Or.elim (step1821 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22174 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h4 tail))))))))))))

theorem step27169 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 156) ∨ v 317 ∨ v 318 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 156 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22265 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27170 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 240) ∨ v 317 ∨ v 318 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 240 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22266 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u1 tail))))))))

theorem step27171 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 256) ∨ v 317 ∨ v 318 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 256 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 317) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 318) := fun z => denied (Or.inr (Or.inr z))
  have u0 : v 1299 := (step26661 v input)
  have u1 : (¬ v 319) := (Or.elim (step781 v input) (fun z => z) (fun tail => (False.elim (tail u0))))
  exact (Or.elim (step22267 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (u1 tail))))))))
end Pair154Certificate
