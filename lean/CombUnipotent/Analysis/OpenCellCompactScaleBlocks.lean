import CombUnipotent.Analysis.OpenCellCompactScaleRestrict

/-! # Block laws for the two-sided Jacobian of a Siegel parabolic -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace ParabolicScale
open MeasureTheory.Measure
variable {P E N : Type*} [Group P] [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- Coordinates in the order $n(Y)m(A)$. The left and right linear maps
on the Levi algebra, and the conjugation action on the vector radical. -/
structure Blocks (P E N : Type*) [Group P] [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup N] [NormedSpace ℝ N] where
  q : P → E × N
  L : P →* (E →L[ℝ] E)
  R : P → E →L[ℝ] E
  C : P →* (N →L[ℝ] N)
  action : E → N → N
  act_cont : ∀ y, Continuous fun x ↦ action x y
  l_cont : Continuous L
  c_cont : Continuous C
  cont : Continuous q
  open_range : IsOpen (Set.range q)
  l_mul : ∀ p u, (L p (q u).1,(q p).2+C p (q u).2) = q (p*u)
  r_mul : ∀ p u, (R p (q u).1,action (q u).1 (q p).2+(q u).2) = q (u*p)
  balanced : ∀ p, (R p).det = (L p).det

omit [FiniteDimensional ℝ E] [TopologicalSpace P] in
theorem det_ne (T : P →* (E →L[ℝ] E)) (p : P) : (T p).det ≠ 0 := by
  have h : (T p).toLinearMap.comp (T p⁻¹).toLinearMap = LinearMap.id := by
    change (T p * T p⁻¹).toLinearMap = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have e := congrArg LinearMap.det h
  rw [LinearMap.det_comp,LinearMap.det_id] at e
  exact left_ne_zero_of_mul_eq_one e

omit [FiniteDimensional ℝ E] in
theorem factor_cont (T : P →* (E →L[ℝ] E)) (ht : Continuous T) :
    Continuous fun p ↦ factor (T p) := by
  have h : Continuous (fun p ↦ |(T p).det⁻¹|) :=
    ((ContinuousLinearMap.continuous_det.comp ht).inv₀ (det_ne T)).abs
  apply continuous_induced_rng.mpr
  change Continuous (fun p ↦ (Real.nnabs (T p).det⁻¹ : ℝ))
  simp_rw [Real.coe_nnabs]
  exact h

namespace Blocks
variable (D : Blocks P E N)

def leftFactor : P →* ℝ≥0 where
  toFun p := factor (D.L p)*factor (D.C p)
  map_one' := by rw [map_one,map_one,factor_one,factor_one,one_mul]
  map_mul' p r := by rw [map_mul,map_mul,factor_mul,factor_mul,mul_mul_mul_comm]

def left (p : P) (x : E × N) : E × N := (D.L p x.1,(D.q p).2+D.C p x.2)

def right (p : P) (x : E × N) : E × N := (D.R p x.1,D.action x.1 (D.q p).2+x.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ N] in
theorem continuous_left : Continuous (Function.uncurry D.left) :=
  ((D.l_cont.comp continuous_fst).clm_apply continuous_snd.fst).prodMk
    ((D.cont.snd.comp continuous_fst).add
      ((D.c_cont.comp continuous_fst).clm_apply continuous_snd.snd))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ N] in
theorem continuous_right (p : P) : Continuous (D.right p) :=
  ((D.R p).continuous.comp continuous_fst).prodMk
    (((D.act_cont _).comp continuous_fst).add continuous_snd)

end Blocks
end ParabolicScale
end Compact
end BMSZ.Analysis.OpenCell
