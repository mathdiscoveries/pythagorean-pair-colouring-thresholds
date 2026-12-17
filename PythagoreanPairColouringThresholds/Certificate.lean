/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PythagoreanPairColouringThresholds.Graph
public import Std.Tactic.BVDecide.LRAT.Checker

@[expose] public section
set_option autoImplicit false

namespace PythagoreanPairColouringThresholds
open Std.Sat

/-- A DIMACS variable minus one, as expected by Lean's LRAT checker. -/
def colourAtom {k : ℕ} (x : ℕ) (c : Fin k) : ℕ := c.val + k * (x - 1)

def vertexClause (k x : ℕ) : CNF.Clause ℕ :=
  .ofLiterals ((List.finRange k).map fun c => (colourAtom x c, true))

def edgeClause {k : ℕ} (x y : ℕ) (c : Fin k) : CNF.Clause ℕ :=
  .ofLiterals [(colourAtom x c, false), (colourAtom y c, false)]

/-- Vertex clauses precede edge clauses. The supplied order fixes the clause numbers
used by a refutation. The third side of a triangle never enters the vertex bounds. -/
def graphCNF (edge : ℕ → ℕ → Bool) (vs : List ℕ) (k : ℕ) : CNF ℕ :=
  let edges := vs.flatMap fun x => vs.flatMap fun y =>
    if x < y ∧ edge x y = true then (List.finRange k).map (edgeClause x y) else []
  ⟨((vs.map (vertexClause k)) ++ edges).toArray⟩

/-- Any proper colouring satisfies the actual CNF on the listed positive vertices.
Only this direction is needed to rule out a colouring by refutation. -/
theorem graphCNF_sat_of_colourable {edge : ℕ → ℕ → Bool} {s : Finset ℕ}
    {vs : List ℕ} {k : ℕ} (vertices : ∀ x ∈ vs, 0 < x ∧ x ∈ s)
    (colouring : Colourable edge s k) : ∃ a, (graphCNF edge vs k).Sat a := by
  obtain ⟨colour, proper⟩ := colouring
  let a (i : ℕ) : Bool := if hx : i / k + 1 ∈ s then
    decide ((colour ⟨i / k + 1, hx⟩).val = i % k) else false
  have decode (x : ℕ) (hx : x ∈ vs) (c : Fin k) :
      a (colourAtom x c) = decide (colour ⟨x, (vertices x hx).2⟩ = c) := by
    have hk : 0 < k := Nat.zero_lt_of_lt c.isLt
    have xpos := (vertices x hx).1
    have back : x - 1 + 1 = x := by omega
    simp [a, colourAtom, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt c.isLt,
      Nat.mod_eq_of_lt c.isLt, back, (vertices x hx).2, Fin.ext_iff]
  refine ⟨a, CNF.sat_of_all_mem_sat ?_⟩
  intro clause hmem
  simp only [CNF.Internal.mem_iff, graphCNF, List.mem_toArray, List.mem_append,
    List.mem_map, List.mem_flatMap] at hmem
  rcases hmem with ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hc⟩
  · let c := colour ⟨x, (vertices x hx).2⟩
    apply CNF.Clause.sat_of_mem_of_eq (lit := (colourAtom x c, true))
    · change _ ∈ (vertexClause k x).literals
      rw [vertexClause, CNF.Clause.literals_ofLiterals]
      exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩
    · simp [decode x hx c, c]
  · split at hc
    next hadj =>
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc
      have ne := proper ⟨x, (vertices x hx).2⟩ ⟨y, (vertices y hy).2⟩ hadj.2
      by_cases heq : colour ⟨x, (vertices x hx).2⟩ = c
      · have hne : colour ⟨y, (vertices y hy).2⟩ ≠ c := fun h => ne (heq.trans h.symm)
        apply CNF.Clause.sat_of_mem_of_eq (lit := (colourAtom y c, false))
        · change _ ∈ (edgeClause x y c).literals
          simp [edgeClause]
        · simp [decode y hy c, hne]
      · apply CNF.Clause.sat_of_mem_of_eq (lit := (colourAtom x c, false))
        · change _ ∈ (edgeClause x y c).literals
          simp [edgeClause]
        · simp [decode x hx c, heq]
    next => simp at hc

/-- The only computational premise is a successful standard-library LRAT check
on the CNF generated from the same graph and vertices. -/
theorem uncolourable_of_lrat {edge : ℕ → ℕ → Bool} {s : Finset ℕ}
    {vs : List ℕ} {k : ℕ} (vertices : ∀ x ∈ vs, 0 < x ∧ x ∈ s)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : Std.Tactic.BVDecide.LRAT.check proof (graphCNF edge vs k) = true) :
    ¬ Colourable edge s k := by
  intro colouring
  obtain ⟨a, ha⟩ := graphCNF_sat_of_colourable vertices colouring
  exact CNF.unsat_iff_not_sat.mp (Std.Tactic.BVDecide.LRAT.check_sound proof _ checked) a ha

end PythagoreanPairColouringThresholds
