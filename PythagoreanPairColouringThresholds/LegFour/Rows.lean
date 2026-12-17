/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import PythagoreanPairColouringThresholds.LegFour.Rows0001
public import PythagoreanPairColouringThresholds.LegFour.Rows0008
public import PythagoreanPairColouringThresholds.LegFour.Rows0022
public import PythagoreanPairColouringThresholds.LegFour.Rows0059
public import PythagoreanPairColouringThresholds.LegFour.Rows0204
public import PythagoreanPairColouringThresholds.LegFour.Rows1203

public section
set_option autoImplicit false

namespace LegFour

/-- Every row `p = 1, …, 5000` passes; larger `p` have no pair with `2pq ≤ 10000`. -/
theorem allRows : BoundaryMask.Covers row 1 5001 :=
  (BoundaryMask.join (BoundaryMask.join rows0001 (BoundaryMask.join rows0008 rows0022)) (BoundaryMask.join rows0059 (BoundaryMask.join rows0204 rows1203)))

end LegFour
