import CombUnipotent.Analysis.NativeRallisQuotientFibre
import CombUnipotent.Analysis.NativeRallisQuotientZero
import CombUnipotent.Analysis.NativeRallisQuotientSum

/-! # The genuine summand at each point of a mixed source -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.RallisRange
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open StarExact StarExact.IntegralTests BMSZ.Theory.GoodIntegral
open scoped Classical Fibres
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2
open BMSZ.Theory.LeviExtension

attribute [local instance] Deck.uniform_sub Deck.count_sub

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [FirstCountableTopology E] [T2Space E] [CompleteSpace E] [PolynormableSpace ℂ E]
  {π : A.G →* (E →L[ℂ] E)} (c : CasselmanWallach d π)
  {xs : DualPart} {y : Orbit.SYD.Cycle}

include c

set_option maxHeartbeats 800000 in
/-- A reading before projecting central signs bounds the actual
assignment of the genuine part pointwise. -/
theorem projected_ranks (a : ranked d xs (⇑π) y) :
    ∃ v, (assignment d xs).has (Deck.action d π) v ∧ MYD.forget v ≤ y := by
  have : CompleteSpace (Deck.space π) := (Deck.closed d π).isComplete.completeSpace_coe
  obtain ⟨F,f,n,h,_,rfl⟩ := a
  obtain ⟨G,g,p,hp,_,he⟩ := Deck.projected_image d c f (xs := xs) h
  have c' := Deck.smooth d π c
  obtain ⟨v,hv,_⟩ := Deck.class_of_bound d c' g he (Deck.genuine d π)
  have hh : (Weak.actual d xs).has (Deck.action d π) (MYD.forget v) :=
    ⟨_,_,rfl,hv,rfl⟩
  let O := orbitRanks A.space xs
  obtain ⟨m,hm,_,eq⟩ := same_section_reading d xs (Deck.genuine d π) c'.strong hh g
  refine ⟨v,hv,?_⟩
  have := Polarized.graded_noetherian f
  have hmn : O.weak G.Gr m = O.weak G.Gr n :=
    (extend_weak O hm (le_max_left m n)).trans (extend_weak O he (le_max_right m n)).symm
  rw [eq,hmn]
  exact weak_le O p hp n

theorem projected_zero (a : ranked d xs (⇑π) 0) :
    (assignment d xs).has (Deck.action d π) 0 := by
  obtain ⟨v,hv,h⟩ := projected_ranks d c a
  have hn := Finsupp.mapDomain_mono (f := MYD.forgetPoint) ((assignment d xs).effective hv)
  rw [Finsupp.mapDomain_zero] at hn
  exact Boundary.marked_zero hv (le_antisymm h hn) ▸ hv

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
