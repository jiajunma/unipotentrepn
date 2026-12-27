import CombUnipotent.Theory.ReductionIdentity

/-! # A single Jordan–Hölder coefficient gives an actual topological intertwiner -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open PacketWeight
open Topology

namespace Action
variable {G : Type} [Group G] {X Y Z : Action G}

/-- The subobject, middle object and quotient with their original
topologies. Both maps commute with the action. -/
structure Short (Y X Z : Action G) where
  i : Y.V →L[ℂ] X.V
  q : X.V →L[ℂ] Z.V
  sub : Y.Intertwines X i
  quot : X.Intertwines Z q
  top : IsEmbedding i
  onto : Function.Surjective q
  openMap : IsOpenMap q
  exact : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap

/-- A topological, equivariant identification. -/
structure Match (Y X : Action G) where
  f : Y.V →L[ℂ] X.V
  intertwines : Y.Intertwines X f
  top : IsEmbedding f
  onto : Function.Surjective f

def Short.match_of_zero (e : Short Y X Z) (h : Subsingleton Z.V) : Match Y X where
  f := e.i
  intertwines := e.sub
  top := e.top
  onto y := by
    change y ∈ LinearMap.range e.i.toLinearMap
    rw [e.exact]
    exact h.elim _ _

end Action

namespace Tower
variable {T : Tower} {s : Kind} {z : Signs}

/-- The irreducible factors of a composition series. They are
indexed by ambient classes, before imposing the orbit condition. -/
inductive Factors (T : Tower) (s : Kind) (z : Signs) :
    Action (T.G s z) → (T.A →₀ ℕ) → Prop where
  | zero {X : Action (T.G s z)} (h : Subsingleton X.V) : Factors T s z X 0
  | step {X Z : Action (T.G s z)} {w : T.A →₀ ℕ} (a : T.A) (ha : T.Irr s z a)
      (e : Action.Short (T.rep s z a) X Z) (tail : Factors T s z Z w) :
      Factors T s z X (atom a + w)

namespace Factors
variable {X : Action (T.G s z)} {w : T.A →₀ ℕ} {a : T.A}

theorem no_tail (h : T.Factors s z X w) (hw : w = 0) : Subsingleton X.V := by
  cases h with
  | zero h => exact h
  | step b _ _ _ =>
    have := DFunLike.congr_fun hw b
    simp [atom] at this

theorem simple_subobject (h : T.Factors s z X w) (hw : w = atom a) :
    Nonempty (Action.Match (T.rep s z a) X) := by
  cases h with
  | zero h =>
    have := DFunLike.congr_fun hw a
    simp [atom] at this
  | @step X Z p b _ e tail =>
    have he : b = a := by
      by_contra hn
      have := DFunLike.congr_fun hw b
      simp [atom,Ne.symm hn] at this
    subst b
    have hp : p = 0 := add_left_cancel (hw.trans (add_zero _).symm)
    exact ⟨e.match_of_zero (tail.no_tail hp)⟩

end Factors
end Tower

end BMSZ.Theory
