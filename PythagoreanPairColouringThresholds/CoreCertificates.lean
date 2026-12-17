/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.Certificate
public import Mathlib.Data.Finset.Sort

@[expose] public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds
open Std.Tactic.BVDecide.LRAT

/-- The recorded certificates number vertex clauses in increasing vertex order. -/
def inducedCNF (edge : ℕ → ℕ → Bool) (s : Finset ℕ) (k : ℕ) : Std.Sat.CNF ℕ :=
  graphCNF edge (s.sort (· ≤ ·)) k

theorem induced_uncolourable_of_lrat {edge : ℕ → ℕ → Bool} {s : Finset ℕ}
    {k : ℕ} (positive : 0 ∉ s) (proof : Array IntAction)
    (h : check proof (inducedCNF edge s k) = true) : ¬ Colourable edge s k := by
  refine uncolourable_of_lrat (edge := edge) (s := s) (k := k)
    (vs := s.sort (· ≤ ·)) ?_ proof h
  intro x hx
  have mem : x ∈ s := (Finset.mem_sort (· ≤ ·)).mp hx
  exact ⟨Nat.pos_of_ne_zero (fun eq => positive (eq ▸ mem)), mem⟩

theorem pair_core_four_of_lrat (proof : Array IntAction)
    (h : check proof (inducedCNF pairEdge pairCore 4) = true) :
    ¬ Colourable pairEdge pairCore 4 :=
  induced_uncolourable_of_lrat (by decide +kernel) proof h

theorem leg_core_three_of_lrat (proof : Array IntAction)
    (h : check proof (inducedCNF legEdge legCore 3) = true) :
    ¬ Colourable legEdge legCore 3 :=
  induced_uncolourable_of_lrat (by decide +kernel) proof h

end PythagoreanPairColouringThresholds
