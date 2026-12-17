/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0001
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0033
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0065
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0097
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0129
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0161
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0193
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0225
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0257
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0289
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0321
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0353
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0385
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0417
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0449
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0481
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0513
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0545
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0577
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0609
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0641
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0673
public import PythagoreanPairColouringThresholds.Boundary.PairSquares0705
public section
set_option autoImplicit false
namespace PairMask
theorem allPairSquares : BoundaryMask.Covers squareMember 1 720 :=
  (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join PairSquares0001 PairSquares0033) (BoundaryMask.join PairSquares0065 (BoundaryMask.join PairSquares0097 PairSquares0129))) (BoundaryMask.join (BoundaryMask.join PairSquares0161 (BoundaryMask.join PairSquares0193 PairSquares0225)) (BoundaryMask.join PairSquares0257 (BoundaryMask.join PairSquares0289 PairSquares0321)))) (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join PairSquares0353 (BoundaryMask.join PairSquares0385 PairSquares0417)) (BoundaryMask.join PairSquares0449 (BoundaryMask.join PairSquares0481 PairSquares0513))) (BoundaryMask.join (BoundaryMask.join PairSquares0545 (BoundaryMask.join PairSquares0577 PairSquares0609)) (BoundaryMask.join PairSquares0641 (BoundaryMask.join PairSquares0673 PairSquares0705)))))
end PairMask
