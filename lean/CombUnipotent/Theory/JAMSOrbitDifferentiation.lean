import CombUnipotent.Theory.JAMSFlowLines
import CombUnipotent.Theory.JAMSAdjointImage
import CombUnipotent.Theory.JAMSJetCoordinates
import CombUnipotent.Theory.JAMSAdjointGenerators

/-! # Infinitesimal conjugation on generators, sums and products -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Analytic
open scoped Matrix.Norms.Operator

theorem curve_gen {f : Family} {n : ℕ} (x : f.Lie n) (y : f.Lie n) :
    FiniteJet (curve x (ι ℂ y)) (ι ℂ x * (ι ℂ y) - (ι ℂ y) * ι ℂ x) := by
  have hp : FiniteJet (fun t ↦ onLie (expPath x t) y) ⁅x, y⁆ := by
    apply (jet_injective (p := fun t ↦ onLie (expPath x t) y)
      (u := ⁅x, y⁆)
      (skewAdjointMatricesLieSubalgebra (f.gram n)).incl.toLinearMap
      (fun _ _ h ↦ Subtype.ext h)).mp
    exact jet_of_deriv (onLie_deriv x y)
  rw [← gen_lie]
  have hcurve : curve x (ι ℂ y) = fun t ↦ ι ℂ (onLie (expPath x t) y) := by
    funext t
    exact fullAction_gen (expPath x t) y
  rw [hcurve]
  exact jet_conjugate_lie hp

theorem curve_const {f : Family} {n : ℕ} (x : f.Lie n) (c : ℂ) :
    FiniteJet (curve x (algebraMap ℂ (f.U n) c)) (ι ℂ x * (algebraMap ℂ (f.U n) c) - (algebraMap
      ℂ (f.U n) c) * ι ℂ x) := by
  rw [gen_algebra_commute x c]
  have hfun : curve x (algebraMap ℂ (f.U n) c) =
      (fun _ : ℂ ↦ algebraMap ℂ (f.U n) c) :=
    funext fun t ↦ curve_smul x c t
  rw [hfun]
  exact FiniteJet.const _

theorem curve_add {f : Family} {n : ℕ} (x : f.Lie n) (u v : f.U n) (hu : FiniteJet (curve x u) (ι ℂ
    x * u - u * ι ℂ x)) (hv : FiniteJet (curve x v) (ι ℂ x * v - v * ι ℂ x)) :
    FiniteJet (curve x (u + v)) (ι ℂ x * (u + v) - (u + v) * ι ℂ x) := by
  have hcurve : curve x (u + v) = fun t ↦ curve x u t + curve x v t := by
    funext t
    exact map_add (f.fullAction n (expPath x t)) u v
  rw [hcurve]
  have hderiv :
      ι ℂ x * (u + v) - (u + v) * ι ℂ x =
        (ι ℂ x * u - u * ι ℂ x) + (ι ℂ x * v - v * ι ℂ x) := by
    rw [mul_add, add_mul]
    abel
  rw [hderiv]
  exact hu.add hv

theorem curve_mul {f : Family} {n : ℕ} (x : f.Lie n) (u v : f.U n) (hu : FiniteJet (curve x u) (ι ℂ
    x * u - u * ι ℂ x)) (hv : FiniteJet (curve x v) (ι ℂ x * v - v * ι ℂ x)) :
    FiniteJet (curve x (u * v)) (ι ℂ x * (u * v) - (u * v) * ι ℂ x) := by
  rw [commutator_leibniz x u v]
  have hcurve : curve x (u * v) = fun t ↦ curve x u t * curve x v t := by
    funext t
    exact map_mul (f.fullAction n (expPath x t)) u v
  rw [hcurve]
  simpa only [curve_zero] using jet_mul hu hv

end BMSZ.Theory.Paper.JAMS.Family
