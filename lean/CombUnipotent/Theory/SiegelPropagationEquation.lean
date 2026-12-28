import CombUnipotent.Theory.SiegelInfinitesimalInvariant

/-! # Uniqueness for a finite system of evaluations -/

noncomputable section

namespace BMSZ.Theory.SiegelPropagation
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal

open NormedSpace

variable {ι : Type} [Fintype ι]

theorem unique (L : (ι → ℂ) →L[ℝ] (ι → ℂ)) (u : ℝ → ι → ℂ)
    (h : ∀ t, HasDerivAt u (L (u t)) t) (h₀ : u 0 = 0) (t : ℝ) : u t = 0 := by
  let v : ℝ → ι → ℂ := fun s ↦ exp ((s-t) • -L) (u s)
  have hv (s : ℝ) : HasDerivAt v 0 s := by
    have ht := (hasDerivAt_exp_smul_const (-L) (s-t)).scomp s ((hasDerivAt_id' s).sub_const t)
    rw [one_smul] at ht
    have hd := ht.clm_apply (h s)
    have he : (exp ((s-t) • -L) * -L) (u s) = exp ((s-t) • -L) (-(L (u s))) := rfl
    simp only [Function.comp_apply,he,map_neg,neg_add_cancel] at hd
    exact hd
  have he := is_const_of_deriv_eq_zero (fun s ↦ (hv s).differentiableAt)
    (fun s ↦ (hv s).deriv) t 0
  dsimp only [v] at he
  erw [sub_self,zero_smul ℝ (-L),exp_zero,h₀,map_zero] at he
  exact he


variable {V : Type} [AddCommGroup V] [Module ℂ V]

def transpose (B : Basis ι ℂ V) (L : End ℂ V) :
    (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  ((LinearMap.pi fun i ↦ ∑ j, (B.repr (L (B i))) j • LinearMap.proj j :
    (ι → ℂ) →ₗ[ℂ] (ι → ℂ)).restrictScalars ℝ).toContinuousLinearMap

theorem transpose_apply (B : Basis ι ℂ V) (L : End ℂ V) (u : Dual ℂ V) (i : ι) :
    transpose B L (fun j ↦ u (B j)) i = u (L (B i)) := by
  change (∑ j, B.repr (L (B i)) j • LinearMap.proj j : Dual ℂ (ι → ℂ))
    (fun j ↦ u (B j)) = _
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,map_sum,map_smul]
    using (congrArg u (B.sum_repr (L (B i))))

theorem dual [FiniteDimensional ℂ V] (L : End ℂ V) (u : ℝ → Dual ℂ V)
    (h : ∀ t v, HasDerivAt (fun s ↦ u s v) (u t (L v)) t)
    (h₀ : ∀ v, u 0 v = 0) (t : ℝ) (v : V) : u t v = 0 := by
  let B := Module.finBasis ℂ V
  have hz : (fun i ↦ u t (B i)) = 0 := by
    refine unique (transpose B L) (fun s i ↦ u s (B i)) ?_ (funext fun i ↦ h₀ (B i)) t
    intro s
    apply hasDerivAt_pi.mpr
    intro i
    rw [transpose_apply]
    exact h s (B i)
  have he : u t = 0 := B.ext fun i ↦ congrFun hz i
  rw [he,LinearMap.zero_apply]

end BMSZ.Theory.SiegelPropagation
