import CombUnipotent.Theory.JAMSWeakFlow
import CombUnipotent.Theory.JAMSRadialMode
import CombUnipotent.Theory.JAMSRootCoefficient
import CombUnipotent.Theory.JAMSRootCoefficientProofs
import CombUnipotent.Theory.JAMSRootCoefficientIdentities
import CombUnipotent.Theory.JAMSBoundaryScalar
import CombUnipotent.Theory.JAMSBoundaryScalarProofs
import CombUnipotent.Theory.JAMSBoundaryScalarIdentities

/-! # From the singular Casimir to the indexed and matched radial equations -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  (A : ℝ → V →L[ℂ] V) (H K E F : Module.End ℂ V)
  (l : V →L[ℂ] ℂ) (z : ℂ)

def shifted (v : V) (t : ℝ) : ℂ := radialForm A l t v

def shiftedD (v : V) (t : ℝ) : ℂ := shifted A l v t + shifted A l (H v) t

theorem shifted_derivative (ha : WeakFlow A H) (v : V) (t : ℝ) :
    HasDerivAt (shifted A l v) (shiftedD A H l v t) t :=
  weighted_derivative _ _ _ (weak_right ha v l t)

theorem shifted_lower (hr : RootIdentities A H K E F) (hl : ∀ v, l (K v) = z * l v)
    (v : V) (t : ℝ) :
    shifted A l (F v) t = b t ^ 2 * shifted A l (E v) t - b t * z * shifted A l v t := by
  obtain ⟨hk, _, _, he, hf⟩ := hr
  exact lower_coefficient (A t).toLinearMap K F E l.toLinearMap (b t) z (Real.exp t) hl
    (root_transport (A t).toLinearMap K E F (b t) hk (he t) (hf t)) v

theorem shifted_second (ha : WeakFlow A H) (hr : RootIdentities A H K E F)
    (hl : ∀ v, l (K v) = z * l v) (v : V) (t : ℝ) :
    HasDerivAt (shiftedD A H l v)
      (4 * z * (b t * shifted A l (E v) t) - 4 * (b t ^ 2 * shifted A l (E (E v)) t)) t := by
  have h := radial_second H E F (radialForm A l t).toLinearMap (b t) z hr.2.2.1
    (fun u ↦ shifted_lower A H K E F l z hr hl u t) v
  change shiftedD A H l v t + shiftedD A H l (H v) t = _ at h
  have hd := sum_derivative _ _ t _ _ (shifted_derivative A H l ha v t)
    (shifted_derivative A H l ha (H v) t)
  rw [h] at hd
  exact hd

theorem shifted_mode (ha : WeakFlow A H) (hr : RootIdentities A H K E F)
    (hl : ∀ v, l (K v) = z * l v) (w : V) (hw : K w = z • w)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (shiftedD A H l w) (modeP z t * shifted A l w t +
      modeQ t * (shifted A l w t - shiftedD A H l w t)) t := by
  let Y := (radialForm A l t).toLinearMap
  have hf : ∀ v, Y (F v) = b t ^ 2 * Y (E v) - b t * z * Y v :=
    fun v ↦ shifted_lower A H K E F l z hr hl v t
  obtain ⟨h₁, h₂⟩ := b_denominators ht
  have he := mode_equation (b t) z (Y w) (Y w + Y (H w)) (Y (E w)) (Y (E (E w))) h₁ h₂
    (mode_first K E F Y (b t) z hr.1 hf w hw)
    (mode_second H K E F Y (b t) z hr.1 hr.2.1 hf w hw)
  have hd := shifted_second A H K E F l z ha hr hl w t
  convert hd using 1
  refine he.symm.trans ?_
  change 4 * b t * z * Y (E w) - 4 * b t ^ 2 * Y (E (E w)) =
    4 * z * (b t * Y (E w)) - 4 * (b t ^ 2 * Y (E (E w)))
  ring

end BMSZ.Theory.Paper.JAMS.RankTwo
