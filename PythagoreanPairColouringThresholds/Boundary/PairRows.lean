/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Boundary.PairRows0001
public import PythagoreanPairColouringThresholds.Boundary.PairRows0033
public import PythagoreanPairColouringThresholds.Boundary.PairRows0065
public import PythagoreanPairColouringThresholds.Boundary.PairRows0097
public import PythagoreanPairColouringThresholds.Boundary.PairRows0129
public import PythagoreanPairColouringThresholds.Boundary.PairRows0161
public import PythagoreanPairColouringThresholds.Boundary.PairRows0193
public import PythagoreanPairColouringThresholds.Boundary.PairRows0225
public import PythagoreanPairColouringThresholds.Boundary.PairRows0257
public import PythagoreanPairColouringThresholds.Boundary.PairRows0289
public import PythagoreanPairColouringThresholds.Boundary.PairRows0321
public import PythagoreanPairColouringThresholds.Boundary.PairRows0353
public import PythagoreanPairColouringThresholds.Boundary.PairRows0385
public import PythagoreanPairColouringThresholds.Boundary.PairRows0417
public import PythagoreanPairColouringThresholds.Boundary.PairRows0449
public import PythagoreanPairColouringThresholds.Boundary.PairRows0481
public section
set_option autoImplicit false
namespace PairMask
theorem allPairRows : BoundaryMask.Covers row 1 510 :=
  (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join PairRows0001 PairRows0033) (BoundaryMask.join PairRows0065 PairRows0097)) (BoundaryMask.join (BoundaryMask.join PairRows0129 PairRows0161) (BoundaryMask.join PairRows0193 PairRows0225))) (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join PairRows0257 PairRows0289) (BoundaryMask.join PairRows0321 PairRows0353)) (BoundaryMask.join (BoundaryMask.join PairRows0385 PairRows0417) (BoundaryMask.join PairRows0449 PairRows0481))))
end PairMask
