/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part476

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step21332 (v : Nat → Prop) (input : SourceCNF v) : v 1938 ∨ v 173 ∨ v 174 ∨ v 176 ∨ v 1937 ∨ v 1940 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1938) := fun z => denied (Or.inl z)
  have h1 : (¬ v 173) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 174) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 176) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1937) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1940) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 175) := (Or.elim (step21145 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h5 tail))))))))
  exact (Or.elim (step8 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21333 (v : Nat → Prop) (input : SourceCNF v) : v 130 ∨ v 129 ∨ v 132 ∨ v 173 ∨ v 174 ∨ v 176 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 130) := fun z => denied (Or.inl z)
  have h1 : (¬ v 129) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 132) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 173) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 174) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 176) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 175) := (Or.elim (step21277 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step8 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21334 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 240) ∨ v 361 ∨ v 362 ∨ v 363 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 240 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 361) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 362) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 363) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 364) := (Or.elim (step526 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step31 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21335 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 336) ∨ v 361 ∨ v 362 ∨ v 363 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 336 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 361) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 362) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 363) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 364 := (Or.elim (step31 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => tail))))))
  exact (Or.elim (step794 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21336 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1248) ∨ v 361 ∨ v 362 ∨ v 363 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1248 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 361) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 362) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 363) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 364) := (Or.elim (step918 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step31 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21337 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1300) ∨ v 361 ∨ v 362 ∨ v 363 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1300 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 361) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 362) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 363) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 364) := (Or.elim (step922 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step31 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h3 z))) (fun tail => (False.elim (u0 tail))))))))

theorem step21338 (v : Nat → Prop) (input : SourceCNF v) : v 138 ∨ v 137 ∨ v 139 ∨ v 361 ∨ v 362 ∨ v 363 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 138) := fun z => denied (Or.inl z)
  have h1 : (¬ v 137) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 139) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 361) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 362) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 363) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : v 364 := (Or.elim (step31 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h5 z))) (fun tail => tail))))))
  exact (Or.elim (step21190 v input) (fun z => (False.elim (z u0))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))

theorem step21339 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 525) ∨ v 394 ∨ v 395 ∨ v 396 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 525 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 394) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 395) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 396) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 393) := (Or.elim (step967 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step33 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21340 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 657) ∨ v 394 ∨ v 395 ∨ v 396 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 657 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 394) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 395) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 396) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 393) := (Or.elim (step971 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step33 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21341 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 669) ∨ v 394 ∨ v 395 ∨ v 396 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 669 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 394) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 395) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 396) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 393) := (Or.elim (step975 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step33 v input) (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21342 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 777) ∨ v 394 ∨ v 395 ∨ v 396 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 777 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 394) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 395) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 396) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 393 := (Or.elim (step33 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step979 v input) (fun z => (False.elim (z u0))) (fun tail => (False.elim (tail h0))))

theorem step21344 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 399) ∨ v 1977 ∨ v 1978 ∨ v 1980 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 399 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1977) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1978) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1980) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1979) := (Or.elim (step1009 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step149 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21345 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 623) ∨ v 1977 ∨ v 1978 ∨ v 1980 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 623 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1977) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1978) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1980) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1979) := (Or.elim (step1537 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step149 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21346 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1055) ∨ v 1977 ∨ v 1978 ∨ v 1980 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1055 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1977) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1978) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1980) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1979) := (Or.elim (step2221 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step149 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21347 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1231) ∨ v 1977 ∨ v 1978 ∨ v 1980 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1231 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1977) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1978) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1980) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1979) := (Or.elim (step2389 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step149 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21349 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1727) ∨ v 1977 ∨ v 1978 ∨ v 1980 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1727 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1977) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1978) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1980) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : v 1979 := (Or.elim (step149 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h3 tail))))))))
  exact (Or.elim (step2721 v input) (fun z => (False.elim (z h0))) (fun tail => (False.elim (tail u0))))

theorem step21351 (v : Nat → Prop) (input : SourceCNF v) : v 1186 ∨ v 1185 ∨ v 1188 ∨ v 1977 ∨ v 1978 ∨ v 1980 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1186) := fun z => denied (Or.inl z)
  have h1 : (¬ v 1185) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1188) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1977) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have h4 : (¬ v 1978) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have h5 : (¬ v 1980) := fun z => denied (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have u0 : (¬ v 1979) := (Or.elim (step21227 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => (False.elim (h2 tail))))))))
  exact (Or.elim (step149 v input) (fun z => (False.elim (h3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (False.elim (h5 tail))))))))

theorem step21352 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 346) ∨ v 1661 ∨ v 1663 ∨ v 1664 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 346 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1661) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1663) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1664) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1662) := (Or.elim (step856 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step131 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21353 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 638) ∨ v 1661 ∨ v 1663 ∨ v 1664 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 638 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1661) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1663) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1664) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1662) := (Or.elim (step1568 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step131 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21354 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 838) ∨ v 1661 ∨ v 1663 ∨ v 1664 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 838 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1661) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1663) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1664) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1662) := (Or.elim (step1936 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step131 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21355 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1246) ∨ v 1661 ∨ v 1663 ∨ v 1664 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1246 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1661) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1663) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1664) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1662) := (Or.elim (step2404 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step131 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21356 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1534) ∨ v 1661 ∨ v 1663 ∨ v 1664 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1534 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1661) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1663) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1664) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1662) := (Or.elim (step2620 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step131 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21357 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 1698) ∨ v 1661 ∨ v 1663 ∨ v 1664 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 1698 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1661) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1663) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1664) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1662) := (Or.elim (step2684 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  exact (Or.elim (step131 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))

theorem step21359 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 814) ∨ v 1085 ∨ v 1087 ∨ v 1088 := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 814 := Classical.byContradiction (fun z => denied (Or.inl z))
  have h1 : (¬ v 1085) := fun z => denied (Or.inr (Or.inl z))
  have h2 : (¬ v 1087) := fun z => denied (Or.inr (Or.inr (Or.inl z)))
  have h3 : (¬ v 1088) := fun z => denied (Or.inr (Or.inr (Or.inr z)))
  have u0 : (¬ v 1086) := (Or.elim (step1892 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  exact (Or.elim (step93 v input) (fun z => (False.elim (h1 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u0 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h2 z))) (fun tail => (False.elim (h3 tail))))))))
end Pair154Certificate
