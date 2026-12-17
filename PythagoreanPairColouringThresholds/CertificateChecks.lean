/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.CoreCertificates
import all Std.Tactic.BVDecide.LRAT.Internal.Checker
import all Std.Tactic.BVDecide.LRAT.Internal.Rup
import all Std.Tactic.BVDecide.LRAT.Internal.Empty
import all Std.Tactic.BVDecide.LRAT.Internal.Delete
import all Std.Tactic.BVDecide.LRAT.Internal.Basic
import all Std.Tactic.BVDecide.LRAT.Internal.Add
import all Std.Tactic.BVDecide.LRAT.Internal.Rat
import all Std.Tactic.BVDecide.LRAT.Internal.Assignment
import all Std.Sat.CNF.Basic

@[expose] public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds.CertificateChecks
open Std.Tactic.BVDecide.LRAT

/-- The four records of certificates/P5-2.lrat.xz, with consecutive addition IDs. -/
def triangleProof : Array IntAction := #[
  .del #[1, 2], .addRup 12 #[-9] #[8, 3, 10, 4, 7],
  .del #[8, 10, 7], .addEmpty 13 #[12, 5, 9, 11, 3, 4, 6]]

/-- Check the page-five refutation against the clauses of the pair graph. -/
theorem triangle_replay : ¬ Colourable pairEdge (page 5) 2 :=
  uncolourable_of_lrat (vs := [1, 2, 3, 4, 5]) (by decide +kernel) triangleProof (by cbv)

/-- Removing the final action leaves the empty clause underived. -/
theorem truncated_rejected :
    check triangleProof.pop (graphCNF pairEdge [1, 2, 3, 4, 5] 2) = false := by cbv

/-- The same proof is invalid for the leg-only graph on these five vertices. -/
theorem changed_graph_rejected :
    check triangleProof (graphCNF legEdge [1, 2, 3, 4, 5] 2) = false := by cbv

end PythagoreanPairColouringThresholds.CertificateChecks
