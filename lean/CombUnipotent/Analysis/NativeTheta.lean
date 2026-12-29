import CombUnipotent.Analysis.NativeFirst
import CombUnipotent.Analysis.NativeQuotient
import CombUnipotent.Theory.GoodCoinvariantJoint
import CombUnipotent.Theory.GoodIntegralOscillatorAction
import CombUnipotent.Theory.WavefrontGermActions

/-!
# The full smooth theta object for the actual classical pair

The two categories are cut out by the smooth Fréchet conditions and the
algebraic length of the compact finite vectors. The action on the source
is the one in the first tensor in (6.8), without taking a dual.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open Theory Theory.GoodIntegral Theory.InducedUnitary Theory.GoodTower
open Theory.WavefrontRow.Incidence
open Symplectic
attribute [local instance] Symplectic.Two.model_poly CompletedTensor.polynormable
  QuotientDual.polynormable_quotient

variable {S A : ClassicalGroup}

/-- Smooth objects at the given cover, in the sense of JAMS, p. 5. -/
def smoothCategory (d : A.CoverData) : GoodCoinvariant.Category :=
  ⟨A.G, {X | CasselmanWallach d (operators X)}⟩

namespace SchrödingerPair

variable (P : SchrödingerPair S A)

/-- Use the same normalized model in the tensor and in the matrix integral. -/
def standard : OscillatorChoice.Standard S A :=
  ⟨P.dim, P.ω, P.model, P.target, P.source, P.normalized⟩

def howePair : GoodCoinvariant.Pair where
  source := smoothCategory P.source
  target := smoothCategory P.target
  W := OscillatorChoice.action (MulEquiv.refl _) (MulEquiv.refl _) P.standard

/-- The closure statement of [How89] used on JAMS, p. 20. It concerns
all smooth inputs of finite length, with no convergence or positivity
restriction and no assertion about the integral or the infinitesimal character. -/
def HoweClosure : Prop := P.howePair.Closed

/-- A singleton scope for the registered closure statement. -/
def howeData : LocalData where
  howePairs := {P.howePair}

theorem howe_scope (Q : GoodCoinvariant.Pair) : Q ∈ P.howeData.howePairs ↔ Q = P.howePair :=
  Iff.rfl

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [T2Space E]
  (π : A.G →* (E →L[ℂ] E))

def fullObject : Theory.Action S.G := by
  have : IsClosed (differences P.ω π : Set (CompletedTensor E (Model P.dim))) :=
    StarExact.relations_closed _
  have : T2Space (CompletedTensor E (Model P.dim) ⧸ differences P.ω π) := inferInstance
  have := QuotientDual.polynormable_quotient (differences P.ω π)
  exact Germs.action (E := CompletedTensor E (Model P.dim) ⧸ differences P.ω π) (full P.ω π)

/-- The closed span in (3.16) is exactly the submodule used for the
analytic action. This identifies the projection on every tensor. -/
theorem full_coinvariants :
    (GoodTower.diagonal (Germs.action π) P.howePair.W).Coinvariants (P.fullObject π) := by
  let N := differences P.ω π
  refine ⟨N.mkQL, N.mkQ_surjective, N.isOpenMap_mkQ, ?_, ?_⟩
  · exact (Submodule.ker_mkQ N).trans (GoodCoinvariant.relations (GoodTower.diagonal (Germs.action π) P.howePair.W))
  intro g v
  change N.mkQ (CompletedTensor.map (π 1) (P.ω.atPoint (g,1)).op.toContinuousLinearMap v) =
    N.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ E)
      (P.ω.atPoint (g,1)).op.toContinuousLinearMap v)
  rw [map_one]
  rfl

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
