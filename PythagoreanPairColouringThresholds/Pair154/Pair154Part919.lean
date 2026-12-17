/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Pair154.Pair154Part918

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
namespace Pair154Certificate
theorem step34044 (v : Nat → Prop) (input : SourceCNF v) : (¬ v 718) := by
  apply Classical.byContradiction
  intro denied
  have h0 : v 718 := Classical.byContradiction (fun z => denied z)
  have u0 : (¬ v 1200) := (step32921 v input)
  have u1 : v 1197 := (Or.elim (step29710 v input) (fun z => z) (fun tail => (False.elim (u0 tail))))
  have u2 : (¬ v 1257) := (Or.elim (step2331 v input) (fun z => (False.elim (z u1))) (fun tail => tail))
  have u3 : v 622 := (step33451 v input)
  have u4 : (¬ v 258) := (Or.elim (step612 v input) (fun z => z) (fun tail => (False.elim (tail u3))))
  have u5 : (¬ v 574) := (Or.elim (step1412 v input) (fun z => z) (fun tail => (False.elim (tail u3))))
  have u6 : (¬ v 1697) := (step34036 v input)
  have u7 : v 237 := (Or.elim (step34043 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u8 : (¬ v 1698) := (Or.elim (step1736 v input) (fun z => (False.elim (z h0))) (fun tail => tail))
  have u9 : v 1008 := (Or.elim (step34042 v input) (fun z => z) (fun tail => (False.elim (tail h0))))
  have u10 : (¬ v 257) := (Or.elim (step507 v input) (fun z => (False.elim (z u7))) (fun tail => tail))
  have u11 : (¬ v 960) := (Or.elim (step2082 v input) (fun z => z) (fun tail => (False.elim (tail u9))))
  have u12 : (¬ v 1260) := (Or.elim (step2146 v input) (fun z => (False.elim (z u9))) (fun tail => tail))
  have u13 : (¬ v 1678) := (Or.elim (step27150 v input) (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => tail))))
  have u14 : (¬ v 1679) := (Or.elim (step17351 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (False.elim (u8 tail))))))))))
  have u15 : v 1677 := (Or.elim (step19628 v input) (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (False.elim (u8 tail))))))))))))
  have u16 : v 959 := (Or.elim (step27396 v input) (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (False.elim (u0 tail))))))))
  have u17 : (¬ v 576) := (Or.elim (step33871 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (z u7))) (fun tail => (Or.elim tail (fun z => (False.elim (z h0))) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => (False.elim (u14 tail))))))))))
  have u18 : v 575 := (Or.elim (step22320 v input) (fun z => (False.elim (z u15))) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u17 tail))))))))
  exact (Or.elim (step1429 v input) (fun z => (False.elim (z u18))) (fun tail => (False.elim (tail u16))))

theorem step34113 (v : Nat → Prop) (input : SourceCNF v) : v 1260 := by
  apply Classical.byContradiction
  intro denied
  have h0 : (¬ v 1260) := fun z => denied z
  have u0 : (¬ v 1200) := (step32921 v input)
  have u1 : v 1197 := (Or.elim (step29710 v input) (fun z => z) (fun tail => (False.elim (u0 tail))))
  have u2 : (¬ v 717) := (Or.elim (step1727 v input) (fun z => z) (fun tail => (False.elim (tail u1))))
  have u3 : (¬ v 1257) := (Or.elim (step2331 v input) (fun z => (False.elim (z u1))) (fun tail => tail))
  have u4 : v 622 := (step33451 v input)
  have u5 : (¬ v 574) := (Or.elim (step1412 v input) (fun z => z) (fun tail => (False.elim (tail u4))))
  have u6 : (¬ v 1038) := (Or.elim (step1520 v input) (fun z => (False.elim (z u4))) (fun tail => tail))
  have u7 : v 900 := (step33652 v input)
  have u8 : (¬ v 720) := (Or.elim (step1714 v input) (fun z => z) (fun tail => (False.elim (tail u7))))
  have u9 : v 1390 := (step34011 v input)
  have u10 : (¬ v 958) := (Or.elim (step2104 v input) (fun z => z) (fun tail => (False.elim (tail u9))))
  have u11 : (¬ v 1006) := (Or.elim (step2152 v input) (fun z => z) (fun tail => (False.elim (tail u9))))
  have u12 : (¬ v 718) := (step34044 v input)
  have u13 : (¬ v 237) := (Or.elim (step33622 v input) (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u12 tail))))))
  have u14 : (¬ v 575) := (Or.elim (step26368 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (False.elim (tail u1))))))))
  have u15 : (¬ v 576) := (Or.elim (step26384 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (False.elim (tail u1))))))))
  have u16 : (¬ v 755) := (Or.elim (step22327 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => (False.elim (u8 tail))))))))
  have u17 : (¬ v 959) := (Or.elim (step22329 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => (False.elim (u8 tail))))))))
  have u18 : (¬ v 318) := (Or.elim (step33971 v input) (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u12 tail))))))))
  have u19 : (¬ v 1008) := (Or.elim (step33774 v input) (fun z => (False.elim (u12 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => tail))))
  have u20 : (¬ v 1677) := (Or.elim (step22320 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u14 z))) (fun tail => (False.elim (u15 tail))))))))
  have u21 : v 960 := (Or.elim (step20078 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u5 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u8 z))) (fun tail => (False.elim (u10 tail))))))))))))
  have u22 : (¬ v 768) := (Or.elim (step1794 v input) (fun z => z) (fun tail => (False.elim (tail u21))))
  have u23 : (¬ v 1040) := (Or.elim (step2086 v input) (fun z => (False.elim (z u21))) (fun tail => tail))
  have u24 : (¬ v 1456) := (Or.elim (step2110 v input) (fun z => (False.elim (z u21))) (fun tail => tail))
  have u25 : (¬ v 397) := (Or.elim (step27183 v input) (fun z => (False.elim (u6 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u23 tail))))))
  have u26 : (¬ v 1005) := (Or.elim (step27587 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (z u4))) (fun tail => (False.elim (u23 tail))))))
  have u27 : v 780 := (Or.elim (step27226 v input) (fun z => (False.elim (z u4))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u23 tail))))))
  have u28 : (¬ v 1679) := (Or.elim (step22370 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u26 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (False.elim (u19 tail))))))))
  have u29 : (¬ v 1343) := (Or.elim (step22369 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u26 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (False.elim (u19 tail))))))))
  have u30 : (¬ v 624) := (Or.elim (step1510 v input) (fun z => z) (fun tail => (False.elim (tail u27))))
  have u31 : (¬ v 756) := (Or.elim (step1762 v input) (fun z => z) (fun tail => (False.elim (tail u27))))
  have u32 : (¬ v 754) := (Or.elim (step27145 v input) (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h0 tail))))))
  have u33 : (¬ v 430) := (Or.elim (step27143 v input) (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (h0 tail))))))
  have u34 : (¬ v 1678) := (Or.elim (step27150 v input) (fun z => (False.elim (u3 z))) (fun tail => (Or.elim tail (fun z => (False.elim (h0 z))) (fun tail => tail))))
  have u35 : (¬ v 207) := (Or.elim (step33982 v input) (fun z => (False.elim (u26 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => (False.elim (h0 tail))))))))))))
  have u36 : (¬ v 189) := (Or.elim (step22036 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u32 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u16 z))) (fun tail => (False.elim (u31 tail))))))))
  have u37 : v 240 := (Or.elim (step33929 v input) (fun z => (False.elim (z u27))) (fun tail => (Or.elim tail (fun z => (False.elim (u35 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => (False.elim (u28 tail))))))))))))
  have u38 : v 420 := (Or.elim (step33956 v input) (fun z => (False.elim (u33 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u36 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u35 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u25 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u30 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u19 z))) (fun tail => (False.elim (u23 tail))))))))))))))))))))))
  have u39 : v 317 := (Or.elim (step27170 v input) (fun z => (False.elim (z u37))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u18 tail))))))
  have u40 : v 361 := (Or.elim (step33902 v input) (fun z => (False.elim (z u37))) (fun tail => (Or.elim tail (fun z => (False.elim (u35 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u12 tail))))))))))
  have u41 : (¬ v 832) := (Or.elim (step1070 v input) (fun z => (False.elim (z u38))) (fun tail => tail))
  have u42 : (¬ v 137) := (Or.elim (step199 v input) (fun z => z) (fun tail => (False.elim (tail u40))))
  have u43 : (¬ v 1245) := (Or.elim (step915 v input) (fun z => (False.elim (z u40))) (fun tail => tail))
  have u44 : v 766 := (Or.elim (step32294 v input) (fun z => (False.elim (u22 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z u39))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u41 tail))))))))
  have u45 : v 1438 := (Or.elim (step33848 v input) (fun z => (False.elim (u20 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u42 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z u37))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u17 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u19 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u23 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u43 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u29 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u24 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u34 z))) (fun tail => (False.elim (u28 tail))))))))))))))))))))))))))
  exact (Or.elim (step1800 v input) (fun z => (False.elim (z u44))) (fun tail => (False.elim (tail u45))))

theorem step34147 (v : Nat → Prop) (input : SourceCNF v) : False := by
  have u0 : (¬ v 1200) := (step32921 v input)
  have u1 : v 1197 := (Or.elim (step29710 v input) (fun z => z) (fun tail => (False.elim (u0 tail))))
  have u2 : (¬ v 717) := (Or.elim (step1727 v input) (fun z => z) (fun tail => (False.elim (tail u1))))
  have u3 : v 622 := (step33451 v input)
  have u4 : (¬ v 574) := (Or.elim (step1412 v input) (fun z => z) (fun tail => (False.elim (tail u3))))
  have u5 : v 900 := (step33652 v input)
  have u6 : (¬ v 720) := (Or.elim (step1714 v input) (fun z => z) (fun tail => (False.elim (tail u5))))
  have u7 : v 1390 := (step34011 v input)
  have u8 : (¬ v 958) := (Or.elim (step2104 v input) (fun z => z) (fun tail => (False.elim (tail u7))))
  have u9 : (¬ v 1006) := (Or.elim (step2152 v input) (fun z => z) (fun tail => (False.elim (tail u7))))
  have u10 : (¬ v 718) := (step34044 v input)
  have u11 : (¬ v 237) := (Or.elim (step33622 v input) (fun z => (False.elim (u8 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u10 tail))))))
  have u12 : (¬ v 447) := (Or.elim (step22324 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (False.elim (u6 tail))))))))
  have u13 : (¬ v 575) := (Or.elim (step26368 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u8 z))) (fun tail => (False.elim (tail u1))))))))
  have u14 : (¬ v 576) := (Or.elim (step26384 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u8 z))) (fun tail => (False.elim (tail u1))))))))
  have u15 : (¬ v 959) := (Or.elim (step22329 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (False.elim (u6 tail))))))))
  have u16 : (¬ v 318) := (Or.elim (step33971 v input) (fun z => (False.elim (u8 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u10 tail))))))))
  have u17 : (¬ v 1008) := (Or.elim (step33774 v input) (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => tail))))
  have u18 : (¬ v 298) := (Or.elim (step33740 v input) (fun z => (False.elim (u8 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => tail))))
  have u19 : v 960 := (Or.elim (step20078 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u4 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u14 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u6 z))) (fun tail => (False.elim (u8 tail))))))))))))
  have u20 : (¬ v 1040) := (Or.elim (step2086 v input) (fun z => (False.elim (z u19))) (fun tail => tail))
  have u21 : (¬ v 1600) := (Or.elim (step2118 v input) (fun z => (False.elim (z u19))) (fun tail => tail))
  have u22 : (¬ v 1005) := (Or.elim (step27587 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (z u3))) (fun tail => (False.elim (u20 tail))))))
  have u23 : v 780 := (Or.elim (step27226 v input) (fun z => (False.elim (z u3))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (u20 tail))))))
  have u24 : (¬ v 1679) := (Or.elim (step22370 v input) (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u22 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u9 z))) (fun tail => (False.elim (u17 tail))))))))
  have u25 : (¬ v 300) := (Or.elim (step706 v input) (fun z => z) (fun tail => (False.elim (tail u23))))
  have u26 : v 297 := (Or.elim (step22340 v input) (fun z => (False.elim (u25 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u18 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u2 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (False.elim (u6 tail))))))))))))
  have u27 : (¬ v 177) := (Or.elim (step347 v input) (fun z => z) (fun tail => (False.elim (tail u26))))
  have u28 : v 1260 := (step34113 v input)
  have u29 : v 317 := (Or.elim (step27178 v input) (fun z => (False.elim (u16 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (False.elim (tail u28))))))
  have u30 : (¬ v 240) := (Or.elim (step33826 v input) (fun z => (False.elim (z u19))) (fun tail => (Or.elim tail (fun z => (False.elim (u27 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u18 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u12 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u13 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u15 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u17 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u20 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z u28))) (fun tail => (Or.elim tail (fun z => (False.elim (u21 z))) (fun tail => (False.elim (u24 tail))))))))))))))))))))))))))
  have u31 : v 190 := (Or.elim (step33923 v input) (fun z => (False.elim (z u29))) (fun tail => (Or.elim tail (fun z => z) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u30 z))) (fun tail => (False.elim (u16 tail))))))))))
  exact (Or.elim (step33927 v input) (fun z => (False.elim (u14 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z u31))) (fun tail => (Or.elim tail (fun z => (False.elim (u11 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u30 z))) (fun tail => (Or.elim tail (fun z => (False.elim (u10 z))) (fun tail => (Or.elim tail (fun z => (False.elim (z u23))) (fun tail => (Or.elim tail (fun z => (False.elim (z u28))) (fun tail => (False.elim (u24 tail))))))))))))))))

theorem unsat (v : Nat → Prop) : ¬ SourceCNF v := step34147 v
end Pair154Certificate
