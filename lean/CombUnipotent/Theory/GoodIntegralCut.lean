import CombUnipotent.Theory.GoodIntegralGram
import CombUnipotent.Theory.GoodAbsoluteStep

/-! # Cartan balls and the exact Haar remainder -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

variable {S A : Stage} {n : ℕ} {X : Smooth A} {T : Theta S X n}
  {b : Witness X} {I : T.Integral b}

def ball (A : Stage) (r : ℝ) := {g | radius A.toClassicalGroup g ≤ r}

theorem compact_ball (A : Stage) (r : ℝ) : IsCompact (ball A r) :=
  A.native.cover.proper.isCompact_preimage
    (A.native.native.compact_mass A.sig A.native.matched.fits r)

theorem measurable_ball (A : Stage) (r : ℝ) : MeasurableSet (ball A r) :=
  (compact_ball A r).measurableSet

abbrev cut (A : Stage) (r : ℝ) (f : A.G → ℂ) := ∫ g in ball A r, f g ∂A.dg

theorem remainder {f : A.G → ℂ} (hf : Integrable f A.dg) (r : ℝ) :
    ‖(∫ g, f g ∂A.dg) - cut A r f‖ ≤
      ∫ g in {g | r ≤ radius A.toClassicalGroup g}, ‖f g‖ ∂A.dg := by
  rw [← integral_add_compl (measurable_ball A r) hf,cut,add_sub_cancel_left]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set hf.norm.integrableOn
      (Filter.Eventually.of_forall (fun g ↦ norm_nonneg _))
      (Filter.Eventually.of_forall fun g hg ↦
        le_of_not_ge (show ¬ radius A.toClassicalGroup g ≤ r from hg)))

theorem actual (I : T.Integral b) (h : S.G) (x u : X.E) (y v : Model T.l) :
    integrand T b h x y u v = fun g ↦ I.matrix.integrand g
      (pureTensor u ((Symplectic.target T.Ω).act h v))
      (pureTensor (b.conjugation x) (bar y)) := by
  rw [integrand_eq]
  funext g
  rw [I.matrix.pure]

theorem target_continuous (T : Theta S X n) (u : X.E) (v : Model T.l) :
    Continuous (fun h ↦ pureTensor u ((Symplectic.target T.Ω).act h v)) :=
  continuous_pureTensor.comp (continuous_const.prodMk
    ((T.Ω.strong v).comp (continuous_id.prodMk continuous_const)))

end BMSZ.Theory.GoodIntegral
