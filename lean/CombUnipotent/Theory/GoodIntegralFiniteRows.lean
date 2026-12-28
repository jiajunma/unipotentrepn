import CombUnipotent.Theory.GoodIntegralTails

/-! # The continuous integral operator on a finite Cartan ball -/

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

variable (M : LiftPlan) {xs : DualPart} {n : ℕ} (p : Paint (n :: xs))
  (f : (M.obj p.tail).G → ℂ) (y v : Model (M.next p).l)

def finiteRow (r : ℝ) (h : (M.obj p).G) : ℂ :=
  (M.next p).after.val h * cut (M.obj p.tail) r (factor M p f h y v)

theorem factor_continuous (hf : Continuous f) :
    Continuous (fun z : (M.obj p).G × (M.obj p.tail).G ↦ factor M p f z.1 y v z.2) :=
  (((M.next p).before.cont.comp continuous_snd).mul (hf.comp continuous_snd)).mul
    ((M.next p).Ω.coeff_continuous v (bar y))

theorem finite_continuous (r : ℝ) (hf : Continuous f) : Continuous (finiteRow M p f y v r) := by
  have : LocallyCompactSpace (M.obj p).G := (M.obj p).native.localG
  have : LocallyCompactSpace (M.obj p.tail).G := (M.obj p.tail).native.localG
  exact (M.next p).after.cont.mul
    (continuous_parametric_integral_of_continuous
      (f := fun h ↦ factor M p f h y v) (factor_continuous M p f y v hf)
      (compact_ball _ r))

theorem factor_integrable (r : ℝ) (hf : Continuous f) (h : (M.obj p).G) :
    IntegrableOn (factor M p f h y v) (ball (M.obj p.tail) r) (M.obj p.tail).dg :=
  ((factor_continuous M p f y v hf).comp
    (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (compact_ball _ r)

end BMSZ.Theory.GoodIntegral
