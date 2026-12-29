import CombUnipotent.Howe.StepTest

/-!
# Equality of the two lifts at a prescribed row

When the integral quotient is nonzero and simple, simplicity of
the full lift is equivalent to equality of the two radicals. Retain
the comparison on tensor representatives in the forward direction.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

open Topology

theorem onto_injective {G : Type} [Group G] {U V : Action G} (s : U.Simple)
    {q : U.V →L[ℂ] V.V} (e : U.Intertwines V q) (h : Function.Surjective q)
    (n : Nontrivial V.V) : Function.Injective q := by
  refine GoodUnitary.Fair.injective s e ?_
  obtain ⟨y,hy⟩ := exists_ne (0 : V.V)
  obtain ⟨x,rfl⟩ := h y
  exact fun hz ↦ hy (DFunLike.congr_fun hz x)

theorem match_of_quotient {G : Type} [Group G] {U V : Action G}
    (s : U.Simple) (q : U.Quotient V) (n : Nontrivial V.V) : Nonempty (Action.Match U V) := by
  obtain ⟨f,e,h,o⟩ := q
  exact ⟨f,e,(isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨f.continuous,onto_injective s e h n,o⟩).isEmbedding,h⟩

namespace IntegralModel
variable {S A : ClassicalGroup} {Q : SchrödingerPair S A} {X : Action A.G}
  {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)

def identification (h : D.matrix.form.ker = differences Q.ω (operators X)) :
    Action.Match (Q.fullObject (operators X)) D.left :=
  ⟨D.projection,D.projection_equivariant,
    (isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨D.projection.continuous,D.injective_iff.mpr h,D.projection_open⟩).isEmbedding,
    D.projection_onto⟩

theorem identifies_class (h : D.matrix.form.ker = differences Q.ω (operators X))
    (z : CompletedTensor X.V (Model Q.dim)) :
    (D.identification h).f ((differences Q.ω (operators X)).mkQ z) = D.matrix.form.ker.mkQ z :=
  D.projection_class z

theorem full_simple_iff (s : D.left.Simple) :
    (Q.fullObject (operators X)).Simple ↔ D.matrix.form.ker = differences Q.ω (operators X) := by
  refine ⟨fun u ↦ D.injective_iff.mp ?_,fun e ↦
    TypeAPacket.matched_simple (TypeAPacket.inverse (D.identification e)) s⟩
  exact onto_injective (V := D.left) (q := D.projection) u
    D.projection_equivariant D.projection_onto s.1

theorem full_unitary_iff (s : X.Simple) (t : D.left.Simple) (u : Unitarizable D.left) :
    Unitarizable (Q.fullObject (operators X)) ↔
      D.matrix.form.ker = differences Q.ω (operators X) := by
  refine ⟨fun b ↦ (D.full_simple_iff t).mp ?_,fun e ↦ unitary_pull (D.identification e) u⟩
  have := s.1
  have := D.paired.left.poly
  exact positive_simple (X := Q.fullObject (operators X)) (d := Q.target)
    (Q.full_casselmanWallach D.paired.left) (Q.full_kernel D.paired.left s.2)
    (Action.quotient_self _) b (quotient_nonzero D.quotient t)

end IntegralModel

end BMSZ.Howe.SmoothTower
