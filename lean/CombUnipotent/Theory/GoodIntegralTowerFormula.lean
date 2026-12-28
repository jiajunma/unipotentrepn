import CombUnipotent.Theory.GoodIntegralTowerSlices

/-! # Identification of the full product and every rectangular truncation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

attribute [local instance] ClassicalGroup.σfinite
variable {M : LiftPlan} {xs : DualPart} {p : Paint xs} {x u : (M.rep p).E}
    {F : List ℝ → (M.obj p).G → ℂ} {L : Kernel (M.obj p) xs.length}

set_option maxHeartbeats 1200000 in
theorem Joint.value (h : Joint M p x u F L) (g : (M.obj p).G) :
    (∫ a, L.K g a ∂L.space.μ) = coefficient (chain M p) g x u := by
  induction h with
  | initial q x u =>
    change (∫ _ : Unit, coefficient (chain M q) g x u ∂Measure.dirac ()) = _
    exact integral_dirac _ _
  | @next ys n q x u y v F L h ih =>
    rw [Kernel.read _ _ _ _ _ ((Joint.next q y v h).absolute g),
      (formula M q g x u y v).2,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    dsimp only
    rw [ih a,row,osc,integrand]
    ring

set_option maxHeartbeats 1200000 in
theorem Joint.rectangle (h : Joint M p x u F L) (g : (M.obj p).G) (rs : List ℝ)
    (len : rs.length = xs.length) :
    (∫ a in L.space.window rs, L.K g a ∂L.space.μ) = F rs g := by
  induction h generalizing rs with
  | initial q x u =>
    change (∫ _ : Unit in Set.univ, coefficient (chain M q) g x u ∂Measure.dirac ()) = _
    rw [setIntegral_univ,integral_dirac]
    exact scalar _ _ _ _ _
  | @next ys n q x u y v F L h ih =>
    cases rs with
    | nil => simp at len
    | cons r rs =>
      rw [Kernel.window _ _ _ _ _ ((Joint.next q y v h).absolute g),
        finiteNext,finiteRow,cut,← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      dsimp only
      rw [ih a rs (Nat.succ.inj len),row,osc,factor]
      ring

end BMSZ.Theory.GoodIntegral.TowerBounds
