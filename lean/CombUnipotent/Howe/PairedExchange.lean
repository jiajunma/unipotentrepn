import CombUnipotent.Howe.ReversedTensor
import CombUnipotent.Howe.TargetOccurrence

/-!
# Passing continuous paired intertwiners back to the given oscillator

The tensor and the Schwartz argument are both conjugated. Thus the
result is complex-linear, while the transport on the space of maps is
conjugate-linear. The inverse identity also applies to the zero map.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.InducedUnitary Heisenberg Heisenberg.TensorIdentification
open SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar Contragredient
open CompletedTensor

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y V : Action S.G}
  (J : U.V →L⋆[ℂ] X.V) (K : V.V →L⋆[ℂ] Y.V)

def restore (P : SchrödingerPair S A)
    (f : P.reversed.howePair.W.V →L[ℂ] (tensor U V).V) :
    P.howePair.W.V →L[ℂ] (tensor Y X).V :=
  (exchange J K).comp (f.comp conjugation)

theorem restore_action (hj : ∀ g x, J (operators U g x) = operators X g (J x))
    (hk : ∀ g y, K (operators V g y) = operators Y g (K y))
    {f : P.reversed.howePair.W.V →L[ℂ] (tensor U V).V}
    (hf : P.reversed.howePair.W.Intertwines (tensor U V) f) :
    P.howePair.W.Intertwines (tensor Y X) (restore J K P f) := by
  rintro ⟨g,h⟩ w
  have e : bar (P.howePair.W.act (g,h) w) =
      P.reversed.howePair.W.act (h,g) (bar w) := by erw [P.reversed_joint h g (bar w),bar_bar]
  change exchange J K (f (bar (P.howePair.W.act (g,h) w))) =
    CompletedTensor.map (operators Y g) (operators X h) (exchange J K (f (bar w)))
  erw [e,hf (h,g)]
  exact exchange_map J K (hj h) (hk g) _

theorem restore_left {J' : X.V →L⋆[ℂ] U.V} {K' : Y.V →L⋆[ℂ] V.V}
    (hj : ∀ x, J' (J x) = x) (hk : ∀ y, K' (K y) = y)
    (f : P.reversed.howePair.W.V →L[ℂ] (tensor U V).V) (w : Model P.dim) :
    exchange K' J' (restore J K P f (bar w)) = f w := by
  change exchange K' J' (exchange J K (f (bar (bar w)))) = f w
  erw [bar_bar]
  exact exchange_left J K hj hk (f w)

variable (c : CasselmanWallach P.target (operators Y))
  (d : CasselmanWallach P.source (operators U))

theorem restore_paired (sy : Y.Simple) (h : P.reversed.howePair.Paired (conjugateRep c) U) :
    P.howePair.Paired (conjugateRep d) Y := by
  obtain ⟨_,_,_,su,f,hf,w,hw⟩ := h
  let J : U.V →L⋆[ℂ] (conjugateRep d).V := toBar (E := U.V)
  let K : (conjugateRep c).V →L⋆[ℂ] Y.V := ofBar (E := Y.V)
  refine ⟨d.conjugate,conjugate_simple d su,c,sy,restore J K P f,
    restore_action J K (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hf,bar w,?_⟩
  intro e
  have h := restore_left J K (J' := ofBar (E := U.V)) (K' := toBar (E := Y.V)) (fun _ ↦ rfl) (fun _ ↦ rfl) f w
  erw [e,map_zero] at h
  exact hw h.symm

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
