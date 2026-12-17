/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.Boundary.LegRows0001
public import PythagoreanPairColouringThresholds.Boundary.LegRows0033
public import PythagoreanPairColouringThresholds.Boundary.LegRows0065
public import PythagoreanPairColouringThresholds.Boundary.LegRows0097
public import PythagoreanPairColouringThresholds.Boundary.LegRows0129
public import PythagoreanPairColouringThresholds.Boundary.LegRows0161
public import PythagoreanPairColouringThresholds.Boundary.LegRows0193
public import PythagoreanPairColouringThresholds.Boundary.LegRows0225
public import PythagoreanPairColouringThresholds.Boundary.LegRows0257
public import PythagoreanPairColouringThresholds.Boundary.LegRows0289
public import PythagoreanPairColouringThresholds.Boundary.LegRows0321
public import PythagoreanPairColouringThresholds.Boundary.LegRows0353
public import PythagoreanPairColouringThresholds.Boundary.LegRows0385
public import PythagoreanPairColouringThresholds.Boundary.LegRows0417
public import PythagoreanPairColouringThresholds.Boundary.LegRows0449
public import PythagoreanPairColouringThresholds.Boundary.LegRows0481
public import PythagoreanPairColouringThresholds.Boundary.LegRows0513
public import PythagoreanPairColouringThresholds.Boundary.LegRows0545
public import PythagoreanPairColouringThresholds.Boundary.LegRows0577
public import PythagoreanPairColouringThresholds.Boundary.LegRows0609
public import PythagoreanPairColouringThresholds.Boundary.LegRows0641
public import PythagoreanPairColouringThresholds.Boundary.LegRows0673
public import PythagoreanPairColouringThresholds.Boundary.LegRows0705
public import PythagoreanPairColouringThresholds.Boundary.LegRows0737
public import PythagoreanPairColouringThresholds.Boundary.LegRows0769
public import PythagoreanPairColouringThresholds.Boundary.LegRows0801
public import PythagoreanPairColouringThresholds.Boundary.LegRows0833
public import PythagoreanPairColouringThresholds.Boundary.LegRows0865
public import PythagoreanPairColouringThresholds.Boundary.LegRows0897
public import PythagoreanPairColouringThresholds.Boundary.LegRows0929
public import PythagoreanPairColouringThresholds.Boundary.LegRows0961
public import PythagoreanPairColouringThresholds.Boundary.LegRows0993
public import PythagoreanPairColouringThresholds.Boundary.LegRows1025
public import PythagoreanPairColouringThresholds.Boundary.LegRows1057
public section
set_option autoImplicit false
namespace LegMask
theorem allLegRows : BoundaryMask.Covers row 1 1080 :=
  (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join LegRows0001 LegRows0033) (BoundaryMask.join LegRows0065 LegRows0097)) (BoundaryMask.join (BoundaryMask.join LegRows0129 LegRows0161) (BoundaryMask.join LegRows0193 LegRows0225))) (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join LegRows0257 LegRows0289) (BoundaryMask.join LegRows0321 LegRows0353)) (BoundaryMask.join (BoundaryMask.join LegRows0385 LegRows0417) (BoundaryMask.join LegRows0449 (BoundaryMask.join LegRows0481 LegRows0513))))) (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join LegRows0545 LegRows0577) (BoundaryMask.join LegRows0609 LegRows0641)) (BoundaryMask.join (BoundaryMask.join LegRows0673 LegRows0705) (BoundaryMask.join LegRows0737 LegRows0769))) (BoundaryMask.join (BoundaryMask.join (BoundaryMask.join LegRows0801 LegRows0833) (BoundaryMask.join LegRows0865 LegRows0897)) (BoundaryMask.join (BoundaryMask.join LegRows0929 LegRows0961) (BoundaryMask.join LegRows0993 (BoundaryMask.join LegRows1025 LegRows1057))))))
end LegMask
