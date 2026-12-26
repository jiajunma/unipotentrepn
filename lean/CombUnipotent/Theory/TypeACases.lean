import CombUnipotent.Theory.TypeAModel

/-! # External inputs for Counting §7 on a fixed group and orbit -/

noncomputable section

namespace BMSZ.Theory.A
open Orbit TypeA Counting Counting.JInduction Counting.Continuation Counting.Symmetric
open scoped Classical

variable {xs g b : DualPart} {p : ℕ} {hs : xs.SortedGE} {cv : Bool} {pq : Signs}

def Paint (q : Bool) (P : YoungDiagram) := if q then AH P else AR P

structure Linear where
  rows : DualPart
  sorted : rows.SortedGE
  positive : ∀ i ∈ rows, 0 < i
  quaternionic : Bool
  even : quaternionic → rows.sum % 2 = 0
  model : Model sorted (rows.sum % 2)
  parameter : Paint quaternionic (diagram rows sorted) → model.U

namespace Linear
variable (L : Linear)

/-- The two sets of real and quaternionic Cartan charts. -/
def Cartans : Prop :=
  if L.quaternionic then Nonempty (QuaternionicInput L.sorted _ L.model.ρ)
  else Nonempty (RealInput L.sorted _ L.model.ρ)

def Vogan : Prop := Function.Injective L.parameter

end Linear

/-- WF records closures of wavefront sets in X. The real group,
the cover and the nilpotent orbit are specified by the indices. -/
structure Unitary (hs : xs.SortedGE) (cv : Bool) (pq : Signs) where
  positive : ∀ i ∈ xs, 0 < i
  size : pq.1 + pq.2 = xs.sum
  model : Model hs (required cv xs)
  X : Type
  cl : SignFixed (diagram xs hs) pq → X
  wf : model.U → X
  topWF : model.U → Set SYD

namespace Unitary
variable (P : Unitary hs cv pq)

def Cartans : Prop := UnitaryInput hs cv pq P.model.ρ

/-- The classical theorem of Barbasch–Vogan and Božičević only for
the top cells of a good-parity group, with transport to the wall. -/
def TopCells : Prop :=
  (∀ c, AtOrbit hs (required cv xs) (P.model.label c) →
    (realize (P.model.cell c)).IsIrreducible) ∧ Function.Injective P.cl ∧
    ∃ e : P.model.OnTop ≃ SignFixed (diagram xs hs) pq,
    ∀ u c, (P.model.lift u).1 = c.val → P.wf u = P.cl (e c)

theorem wavefront (t : P.TopCells) (w : P.model.Witness) :
    Nonempty (Wavefront w.cells w.evaluation P.cl P.wf) := by
  obtain ⟨hi,hs,e,he⟩ := t
  refine ⟨⟨hi,e,hs,?_⟩⟩
  intro u c hu
  apply he u c
  rw [← w.same.2.2.2]
  exact hu

end Unitary

inductive Problem where
  | linear (L : Linear)
  | unitary {xs : DualPart} {hs : xs.SortedGE} {cv : Bool} {pq : Signs}
      (P : Unitary hs cv pq)

namespace Problem

def OnModel (A : ∀ {xs : DualPart} {hs : xs.SortedGE} {p : ℕ}, Model hs p → Prop) :
    Problem → Prop
  | .linear L => A L.model
  | .unitary P => A P.model

def Cartans : Problem → Prop
  | .linear L => L.Cartans
  | .unitary P => P.Cartans

end Problem

/-- Normalized smooth induction by the distinguished complex GL
representation is recorded as a relation on classes. -/
structure Reduction where
  xs : DualPart
  g : DualPart
  b : DualPart
  hs : xs.SortedGE
  cv : Bool
  pq : Signs
  s : Split xs (required cv xs) g b
  fits : b.sum ≤ pq.1 ∧ b.sum ≤ pq.2
  full : Unitary hs cv pq
  good : Unitary s.sortedG cv (residual pq b.sum)
  relates : good.model.U → full.model.U → Prop

namespace Reduction
variable (J : Reduction)

/-- Irreducibility and membership of the normalized induction. -/
def Lands : Prop := ∀ v, ∃! u, J.relates v u

/-- Only nonemptiness and incidence in the top dimension are needed
from Barbasch [Bar00, Corollary 5.0.10]. -/
def Barbasch : Prop :=
  ∀ v u, J.relates v u → (J.full.topWF u).Nonempty ∧
    ∀ o, J.good.wf v = J.good.cl o → ∀ F ∈ J.full.topWF u, Induction.Occurs J.b o.val.val F

end Reduction

end BMSZ.Theory.A
