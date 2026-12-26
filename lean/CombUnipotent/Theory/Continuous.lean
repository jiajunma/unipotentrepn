import Mathlib.RepresentationTheory.Basic
import CombUnipotent.Analysis.Consequences

/-!
# Continuous intertwiners and the Hausdorff quotient

These definitions use topological vector spaces, including non-normable
Fréchet spaces. Smoothness and moderate growth are extra conditions on
the family of representations under consideration.
-/

noncomputable section

namespace BMSZ.Theory

/-- The underlying action of a representation on a complex topological vector space. -/
structure Action (G : Type) [Group G] where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [top : TopologicalSpace V]
  [tadd : IsTopologicalAddGroup V]
  [tsmul : ContinuousSMul ℂ V]
  [hausdorff : T2Space V]
  act : Representation ℂ G V
  cont : ∀ g, Continuous (act g)

attribute [instance] Action.add Action.mod Action.top Action.tadd Action.tsmul Action.hausdorff

namespace Action
variable {G H : Type} [Group G] [Group H]

def Simple (X : Action G) : Prop :=
  Nontrivial X.V ∧ ∀ W : Submodule ℂ X.V, IsClosed (W : Set X.V) →
    (∀ g v, v ∈ W → X.act g v ∈ W) → W = ⊥ ∨ W = ⊤

def Intertwines (X Y : Action G) (f : X.V →L[ℂ] Y.V) : Prop :=
  ∀ g v, f (X.act g v) = Y.act g (f v)

def Quotient (X Y : Action G) : Prop :=
  ∃ f : X.V →L[ℂ] Y.V, X.Intertwines Y f ∧ Function.Surjective f ∧ IsOpenMap f

theorem quotient_self (X : Action G) : X.Quotient X :=
  ⟨ContinuousLinearMap.id ℂ _, fun _ _ ↦ rfl, Function.surjective_id, IsOpenMap.id⟩

/-- Dimension at most one, including the case where the Hom space is zero.
The pointwise formula works for actions of infinite-dimensional spaces. -/
def AtMostOne (X Y : Action G) : Prop :=
  ∀ f g : X.V →L[ℂ] Y.V, X.Intertwines Y f → X.Intertwines Y g →
    (∃ v, f v ≠ 0) → ∃ c : ℂ, ∀ v, g v = c • f v

/-- The closure is needed for the Hausdorff coinvariants in §3.4. -/
def relations (X : Action (G × H)) : Submodule ℂ X.V :=
  (Submodule.span ℂ {v | ∃ (h : H) (w : X.V), v = X.act (1,h) w - w}).topologicalClosure

def Coinvariants (X : Action (G × H)) (Y : Action G) : Prop :=
  ∃ q : X.V →L[ℂ] Y.V, Function.Surjective q ∧ IsOpenMap q ∧
    LinearMap.ker q.toLinearMap = X.relations ∧ ∀ g v, q (X.act (g,1) v) = Y.act g (q v)

end Action
end BMSZ.Theory
