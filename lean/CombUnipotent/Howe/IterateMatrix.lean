import CombUnipotent.Howe.IterateOscillator

/-!
# Changing both the source and the oscillator in the integral

Only a compact finite test on the second variable of the new
smooth dual has to be matched in the original dual.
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

open MeasureTheory.Measure
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace IntegralModel
variable {S A : ClassicalGroup} {Q R : SchrödingerPair S A}
  {X Z : Action A.G} {m n : Measure A.G} [m.IsHaarMeasure] [n.IsHaarMeasure]
  (D : IntegralModel Q X m) (F : IntegralModel R Z n)
  (T : OscillatorMatch Q R) (e : X.V ≃L[ℂ] Z.V)
  (he : ∀ g x, e (X.act g x) = Z.act g (e x))

include he

theorem match_dual {w : F.Y.V} (hw : FiniteOrbit A.native.K.subtype (operators F.Y) w) :
    ∃ v, ∀ x, D.J x v = F.J (e x) w := by
  let L := F.J.comp e.toLinearEquiv.toLinearMap
  have b : Contragredient Q.source (operators X) (operators F.Y) L := by
    refine ⟨D.paired.left,F.paired.right,
      F.paired.pairing.continuous.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd),
      ?_,?_,?_⟩
    · intro x hx
      exact e.injective ((F.paired.pairing.left _ hx).trans (map_zero e).symm)
    · intro y hy
      apply F.paired.pairing.right
      intro z
      obtain ⟨x,rfl⟩ := e.surjective z
      exact hy x
    · intro g x y
      change F.J (e x) (F.Y.act g y) = F.J (e (X.act g⁻¹ x)) y
      rw [he]
      exact F.paired.pairing.adjoint g _ _
  exact D.paired.match_finite b hw

theorem match_integral {v : D.Y.V} {w : F.Y.V} (h : ∀ x, D.J x v = F.J (e x) w)
    (z : CompletedTensor X.V (Model Q.dim)) (f : Model R.dim) :
    F.matrix.form (CompletedTensor.congr e T.e z) (pureTensor w f) =
      (haarScalarFactor n m : ℝ) •
        D.matrix.form z (pureTensor v (bar (T.e.symm (bar f)))) := by
  let L : CompletedTensor X.V (Model Q.dim) →L[ℂ] ℂ :=
    ⟨D.matrix.form.flip (pureTensor v (bar (T.e.symm (bar f)))),
      D.matrix.continuous_form.comp (continuous_id.prodMk continuous_const)⟩
  let M : CompletedTensor Z.V (Model R.dim) →L[ℂ] ℂ :=
    ⟨F.matrix.form.flip (pureTensor w f),
      F.matrix.continuous_form.comp (continuous_id.prodMk continuous_const)⟩
  suffices a : M.comp (CompletedTensor.congr e T.e).toContinuousLinearMap =
      (haarScalarFactor n m : ℝ) • L from DFunLike.congr_fun a z
  apply CompletedTensor.ext
  intro x u
  change F.matrix.form (CompletedTensor.congr e T.e (pureTensor x u)) (pureTensor w f) =
    (haarScalarFactor n m : ℝ) • D.matrix.form (pureTensor x u) (pureTensor v (bar (T.e.symm (bar f))))
  rw [CompletedTensor.congr_pure,F.matrix.formula,D.matrix.formula]
  change (∫ g, F.J (Z.act g (e x)) w * R.ω.coeff (1,g) (T.e u) f ∂n) =
    (haarScalarFactor n m : ℝ) • ∫ g, D.J (X.act g x) v *
      Q.ω.coeff (1,g) u (bar (T.e.symm (bar f))) ∂m
  simp only [T.coefficient,h,he]
  have := A.native.localG
  have hs (r : A.G → ℂ) : (∫ g, r g ∂n) = (haarScalarFactor n m : ℝ) • ∫ g, r g ∂m := by
    conv_lhs => rw [isMulLeftInvariant_eq_smul n m,integral_smul_nnreal_measure,NNReal.smul_def]
  exact hs _

end IntegralModel

end BMSZ.Howe.SmoothTower
