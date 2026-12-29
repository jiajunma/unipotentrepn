import CombUnipotent.Analysis.NativeRallisRealStrong
import CombUnipotent.Analysis.NativeRallisDenseActual

/-! # Independence of the small parabolic chart at ordinary convergence -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open OscillatorChoice.Rallis Family Family.SiegelFactors Directional
open Moment.Cycle.Stabilizer.FamilyBounds
namespace RallisRange

open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {L : Sections R} {Y Y' : Sections U}
  {E H : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H]
  {π : A.G →* (E →L[ℂ] E)} {B : Pairing E H}

theorem integral_data_equiv (p : F.IntegralData π B L Y) (q' : F.IntegralData π B L Y') :
    ∃ e : Y.X ≃L[ℂ] Y'.X, ∀ g x, e (Y.τ g x) = Y'.τ g (e x) := by
  obtain ⟨D,_,h⟩ := p
  obtain ⟨D',_,h'⟩ := q'
  let := D.add
  let := D.mod
  let := D.top
  let := D'.add
  let := D'.mod
  let := D'.top
  let i := ContinuousLinearEquiv.refl ℂ L.X
  have a := D.compact.compare (f := i.toContinuousLinearMap) D'.compact.toCompactPair
    R.native.separates i.injective (fun _ _ ↦ rfl)
  exact Presents.equiv h h' i a (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem transport_assignment {C : Associated.{0} U.G} {v : MarkedCycle}
    (h : C.has Y.τ v) (e : Y.X ≃L[ℂ] Y'.X)
    (he : ∀ g x, e (Y.τ g x) = Y'.τ g (e x)) : C.has Y'.τ v := by
  obtain ⟨a,b,ha,hb,hv⟩ := C.exact (r := Y'.τ) h e.toContinuousLinearMap
    e.isOpenMap e.surjective he
  have : Subsingleton e.toContinuousLinearMap.ker := by
    refine ⟨fun x y ↦ Subtype.ext (e.injective ?_)⟩
    exact (LinearMap.mem_ker.mp x.prop).trans (LinearMap.mem_ker.mp y.prop).symm
  rwa [hv,C.zero ha,zero_add]

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
