import CombUnipotent.Analysis.PositiveForm
import CombUnipotent.Theory.JAMSWeightCoefficientsProofs
import CombUnipotent.Theory.JAMSWeakFlow
import CombUnipotent.Theory.JAMSCutoffSlopeProofs
import CombUnipotent.Theory.JAMSCutoffSlopeIdentities

/-! # Differentiating both arguments of a continuous positive form along a weak flow -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis RankTwo CompactRow Minimal
open scoped ComplexConjugate

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {U : ℝ → V →L[ℂ] V} {H : Module.End ℂ V} {B : Positive.Form V}

/-- Fixed continuous operators may be applied on either side before pairing.
The two partial derivatives are tested against the continuous dual. -/
theorem weak_form_derivative (h : WeakFlow U H) (hu : ∀ v, Continuous fun t ↦ U t v)
    (hc : Continuous fun z : V × V ↦ B z.1 z.2) (hb : ∀ x, Positive.Nonnegative (B x x))
    (S T : V →L[ℂ] V) (x y : V) (t : ℝ) :
    HasDerivAt (fun r ↦ B (S (U r x)) (T (U r y)))
      (B (S (U t (H x))) (T (U t y)) + B (S (U t x)) (T (U t (H y)))) t := by
  apply diagonal_derivative (fun r s ↦ B (S (U r x)) (T (U s y)))
    (fun r s ↦ B (S (U r (H x))) (T (U s y)))
    (fun r s ↦ B (S (U r x)) (T (U s (H y))))
  · intro r s
    obtain ⟨l, hl⟩ := continuous_slice B hc (T (U s y))
    have hd := conjugate_derivative _ _ _ (weak_right h x (l.comp S) r)
    simpa only [ContinuousLinearMap.comp_apply, hl, Positive.hermitian hb] using hd
  · intro r s
    obtain ⟨l, hl⟩ := continuous_slice B hc (S (U r x))
    simpa only [ContinuousLinearMap.comp_apply, hl] using weak_right h y (l.comp T) s
  · exact hc.comp ((S.continuous.comp ((hu (H x)).comp continuous_fst)).prodMk
      (T.continuous.comp ((hu y).comp continuous_snd)))
  · exact hc.comp ((S.continuous.comp ((hu x).comp continuous_fst)).prodMk
      (T.continuous.comp ((hu (H y)).comp continuous_snd)))

end BMSZ.Theory.Paper.JAMS
