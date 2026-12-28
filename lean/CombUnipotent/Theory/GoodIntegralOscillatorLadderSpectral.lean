import CombUnipotent.Theory.GoodIntegralOscillatorLadderPolar

/-! # Orthonormal real axes for the positive position matrix -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

def forget (n : ℕ) : Euclid n ≃L[ℝ] Coord n := EuclideanSpace.equiv _ _

theorem metric (x y : Euclid n) : dot (forget n x) (forget n y) = ⟪x,y⟫_ℝ := by
  change (∑ i, x i * y i) = _
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

def axes (B : OrthonormalBasis (Fin n) ℝ (Euclid n)) : Frame n where
  v i := forget n (B i)
  expansion x := by
    obtain ⟨x,rfl⟩ := (forget n).surjective x
    have h := congrArg (forget n) (B.sum_repr x)
    simpa only [map_sum,map_smul,metric,OrthonormalBasis.repr_apply_apply] using h
  unit i := by rw [metric,real_inner_self_eq_norm_sq,B.orthonormal.norm_eq_one,one_pow]

theorem spectral (P : Coord n ≃L[ℝ] Coord n) (h : ∀ v w, dot v (P w) = dot (P v) w)
    (hp : ∀ x, x ≠ 0 → ∀ t : ℝ, P x = t • x → 0 < t) :
    ∃ (B : Frame n) (t : Fin n → ℝ), Axis B t P := by
  let U := forget n
  let T := ((U.trans P).trans U.symm).toLinearEquiv.toLinearMap
  have he (v : Euclid n) : U (T v) = P (U v) := U.apply_symm_apply _
  have hs : T.IsSymmetric := by
    intro x y
    rw [← metric,← metric x (T y)]
    change dot (U (T x)) (U y) = dot (U x) (U (T y))
    rw [he,he,h]
  have hf : finrank ℝ (Euclid n) = n := finrank_euclideanSpace_fin
  let B := hs.eigenvectorBasis hf
  let t := hs.eigenvalues hf
  have ha (i) : P ((axes B).v i) = t i • (axes B).v i := by
    have hb : T (B i) = t i • B i := hs.apply_eigenvectorBasis hf i
    change P (U (B i)) = t i • U (B i)
    rw [← he,hb,map_smul]
  refine ⟨axes B,t,fun i ↦ hp _ ?_ _ (ha i),h,ha⟩
  intro hz
  have ho := (axes B).unit i
  simp [hz,dot] at ho

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
