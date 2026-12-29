import CombUnipotent.Analysis.NativeRallisRealEquiv
import CombUnipotent.Analysis.IntegralCycleFamilyAdjoint

/-! # Comparing realizations of a real parabolic induction on fixed rows -/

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
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {Y Y' : Sections U} {ψ : u.frame.native.large →* ℂ}
  {v : MarkedCycle}

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E] in
theorem wave_of_transfer
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : ranked (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2)) (⇑π) (MYD.forget v))
    (h : RealTransfer u (⇑π) (⇑Y.τ)) :
    Nonempty (Weak.RealCycles Z u π Y.τ) := by
  let m := source_classes u v
  have hm : ranked (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2)) (⇑π)
      (RealClasses.encode m) := by rw [show RealClasses.encode m = _ from source_encoding u hv]; exact a
  obtain ⟨b,hb,ht⟩ := h.transfer m (h.source_sv m hm)
  exact ⟨m,_,hm,Weak.rank_of_actual _ _ (h.target_sv _ ht),b,hb,rfl⟩

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E] in
theorem transfer_along (h : RealTransfer u (⇑π) (⇑Y.τ))
    (e : Y.X ≃L[ℂ] Y'.X) (he : ∀ g x, e (Y.τ g x) = Y'.τ g (e x)) :
    Nonempty (RealTransfer u (⇑π) (⇑Y'.τ)) := by
  refine ⟨h.before,h.after,h.source_sv,h.transfer,?_⟩
  intro n hn
  obtain ⟨ρ,v,heq,hv,hv'⟩ := h.target_sv n hn
  have hh : ρ = Y.τ := MonoidHom.ext fun g ↦ congrFun heq g
  subst ρ
  exact ⟨Y'.τ,v,rfl,transport_assignment hv e he,hv'⟩

omit [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem transfer_from_chart (r : SmoothPair A π σ B) (hψ : u.frame.native.Natural ψ)
    (hY : InducedCharts π σ u ψ Y) (w : Weak.RealCycles Z u π Y.τ) :
    Nonempty (RealTransfer u (⇑π) (⇑Y.τ)) := by
  have hs := InducedCharts.strong r hψ hY
  exact ⟨Weak.RealCycles.transfer Z u r.genuine (hY.genuine hψ)
    (Weak.adjoint (Z.phase k).source r.strong) (Weak.adjoint (Z.phase i).target hs)
    r.strong hs w⟩

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
