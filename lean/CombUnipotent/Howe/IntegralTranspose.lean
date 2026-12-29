import CombUnipotent.Howe.DualMetric

/-!
# Moving an intertwiner across the matrix integral

Both tensor arguments are completed. The scalar is fixed by the
two choices of left Haar measure in JAMS (6.8).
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

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A}
  {X Z : Action A.G} {m n : Measure A.G} [m.IsHaarMeasure] [n.IsHaarMeasure]
  (D : IntegralModel Q X m) (F : IntegralModel Q Z n)
  (f : X.V →L[ℂ] Z.V) (hf : X.Intertwines Z f)

theorem move_pure (z : CompletedTensor X.V (Model Q.dim)) (w : F.Y.V) (v : Model Q.dim) :
    F.matrix.form (Q.tensorMap f z) (pureTensor w v) =
      (haarScalarFactor n m : ℝ) •
        D.matrix.form z (pureTensor (D.paired.transpose F.paired f hf w) v) := by
  let L : CompletedTensor X.V (Model Q.dim) →L[ℂ] ℂ :=
    ⟨D.matrix.form.flip (pureTensor (D.paired.transpose F.paired f hf w) v),
      D.matrix.continuous_form.comp (continuous_id.prodMk continuous_const)⟩
  let M : CompletedTensor Z.V (Model Q.dim) →L[ℂ] ℂ :=
    ⟨F.matrix.form.flip (pureTensor w v),
      F.matrix.continuous_form.comp (continuous_id.prodMk continuous_const)⟩
  suffices a : M.comp (Q.tensorMap f) = (haarScalarFactor n m : ℝ) • L from
    DFunLike.congr_fun a z
  apply CompletedTensor.ext
  intro x u
  change F.matrix.form (Q.tensorMap f (pureTensor x u)) (pureTensor w v) =
    (haarScalarFactor n m : ℝ) • D.matrix.form (pureTensor x u)
      (pureTensor (D.paired.transpose F.paired f hf w) v)
  rw [Q.tensorMap_pure,F.matrix.formula,D.matrix.formula]
  change (∫ g, F.J (Z.act g (f x)) w * Q.ω.coeff (1,g) u v ∂n) =
    (haarScalarFactor n m : ℝ) • ∫ g, D.J (X.act g x)
      (D.paired.transpose F.paired f hf w) * Q.ω.coeff (1,g) u v ∂m
  have he (g : A.G) : f (X.act g x) = Z.act g (f x) := hf g x
  simp only [D.paired.transpose_pair,he]
  have := A.native.localG
  have hs (r : A.G → ℂ) : (∫ g, r g ∂n) = (haarScalarFactor n m : ℝ) • ∫ g, r g ∂m := by
    conv_lhs => rw [isMulLeftInvariant_eq_smul n m,integral_smul_nnreal_measure,NNReal.smul_def]
  exact hs _

theorem move_integral (z : CompletedTensor X.V (Model Q.dim))
    (w : CompletedTensor F.Y.V (Model Q.dim)) :
    F.matrix.form (Q.tensorMap f z) w = (haarScalarFactor n m : ℝ) •
      D.matrix.form z (Q.tensorMap (D.paired.transpose F.paired f hf) w) := by
  let L : CompletedTensor D.Y.V (Model Q.dim) →L[ℂ] ℂ :=
    ⟨D.matrix.form z,D.matrix.continuous_form.comp (continuous_const.prodMk continuous_id)⟩
  let M : CompletedTensor F.Y.V (Model Q.dim) →L[ℂ] ℂ :=
    ⟨F.matrix.form (Q.tensorMap f z),
      F.matrix.continuous_form.comp (continuous_const.prodMk continuous_id)⟩
  suffices a : M = (haarScalarFactor n m : ℝ) • L.comp
      (Q.tensorMap (D.paired.transpose F.paired f hf)) from DFunLike.congr_fun a w
  apply CompletedTensor.ext
  intro x u
  change F.matrix.form (Q.tensorMap f z) (pureTensor x u) =
    (haarScalarFactor n m : ℝ) • D.matrix.form z
      (Q.tensorMap (D.paired.transpose F.paired f hf) (pureTensor x u))
  rw [Q.tensorMap_pure]
  exact D.move_pure F f hf z x u

end IntegralModel
end BMSZ.Howe.SmoothTower
