import CombUnipotent.Theory.GoodIntegralFullDiagram
import CombUnipotent.Analysis.IntegralCycleFamilyFixed

/-! # All real-form and determinant tests on the two full lifts -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.FullBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open StarExact StarExact.IntegralTests
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (F : ClassicalGroup.Family A U R s xs q)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {w : MarkedCycle}

abbrev terminal (π : A.G →* (X →L[ℂ] X)) (k : Cases s xs) :=
  weighted ((F.χ k).val.comp F.ι) (twice (F.d k) ((F.γ k).twist π))

variable (a : A.CoverData) (h : Setup s xs q)
  (ht : Tests F) (hc : Readings F) (hu : Layers.Admits A.dk A.native.K.subtype π)
  (hw : onOrbit a (DualPart.momentDescent xs (q.1+q.2)) π w)

include h ht hc hu hw in
theorem twisted (k : Cases s xs) : ∃ z, F.W.has (terminal F π k) z := by
  have ho (hb : k.val.2 = true) : A.sig.kind = .B ∨ A.sig.kind = .D := by
    rw [(F.d k).src,F.kind k]
    rcases switched k hb with hs|hs <;> simp [hs,Kind.dual]
  have hp := twist a (F.γ k) ho (from_compact _ _ (ht k)) hw
  have he := (test_data (q := q) h.part h.star_even (Submodule.zero_mem _) k.prop).1
  obtain ⟨v,z,_,_,hz,_⟩ := diagram (F.d k) (F.phase k) h (F.kind k)
    F.source (F.signs k) he F.final (twist_admits hu continuous_subtypeVal (F.γ k)) hp
  refine ⟨MYD.forget z,F.forgets k ((hc k).2 ?_ ?_ hz)⟩
  · exact full_strong _ _ continuous_id
  exact full_domain _

include h ht hc hu hw in
theorem direct_sum : ∃ z, F.W.has (piAct (terminal F π)) z := by
  choose v hv using twisted F a h ht hc hu hw
  exact ⟨_,F.W.sum hv⟩

end BMSZ.Theory.GoodIntegral.FullBound
