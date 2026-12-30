import CombUnipotent.Howe.SymbolSpread
import CombUnipotent.Annihilator.LeadingSymbol

/-!
# The highest Verma coefficient along a line

Extract the homogeneous term of a chosen degree from each scalar
polynomial. Only polynomial functions on the line are tested.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module LieAlgebra
open scoped Classical

namespace Flag.Roots
variable {D : LieData} {B : Flag D} (R : B.Roots)

open Polynomial

theorem radial_coefficient (d : ℕ) :
    ∃ t : Dual ℂ (ℂ → ℂ), ∀ (c : ℂ) (k : ℕ),
      t (fun a : ℂ ↦ c * a ^ k) = if k = d then c else 0 := by
  let v : ℂ[X] →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun p a ↦ p.eval a
      map_add' := fun p q ↦ funext fun a ↦ eval_add
      map_smul' := fun c p ↦ funext fun a ↦ by simp }
  have hi : Function.Injective v := by
    intro p q h
    exact Polynomial.funext (congrFun h)
  obtain ⟨w,hw⟩ := v.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨(lcoeff ℂ d).comp w,fun c k ↦ ?_⟩
  have he : (fun a : ℂ ↦ c * a ^ k) = v (C c * X^k) := by
    ext a
    simp [v]
  rw [he,LinearMap.comp_apply,show w (v (C c * X^k)) = C c * X^k from
    DFunLike.congr_fun hw _]
  simp [eq_comm]

theorem cartan_coefficient (μ : B.Weight) (d : ℕ) :
    ∃ t : Dual ℂ (B.Weight → ℂ), Short t d ∧
      ∀ H : B.h, t (B.weightEval H ^ d) = μ H ^ d := by
  obtain ⟨u,hu⟩ := radial_coefficient d
  let v : (B.Weight → ℂ) →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun f a ↦ f (a • μ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨u.comp v,?_,fun H ↦ ?_⟩
  · intro l hl
    have he : v (word B.weightEval l) = fun a : ℂ ↦ word μ l * a ^ l.length := by
      ext a
      clear hl
      induction l with
      | nil => simp [word,v]
      | cons x l ih =>
        change word B.weightEval l (a • μ) = _ at ih
        change word B.weightEval (x::l) (a • μ) = _
        rw [word_cons,Pi.mul_apply,ih,word_cons,List.length_cons,pow_succ]
        change (a * μ x) * _ = _
        ring
    rw [LinearMap.comp_apply,he,hu,ite_eq_right hl.ne]
  have he : v (B.weightEval H ^ d) = fun a : ℂ ↦ μ H ^ d * a ^ d := by
    ext a
    simp [v,weightEval,mul_pow,mul_comm]
  rw [LinearMap.comp_apply,he,hu,ite_eq_left rfl]

theorem cartan_symbol (z : Subalgebra.center ℂ D.U)
    (hz : ∀ ν : B.Weight, R.canonical.χ ν z = 0) (d : ℕ) (μ : B.Weight) :
    (⇑(R.cartanForms μ) : D.L → ℂ)^d ∈ D.killedSymbols z d := by
  let b := Basis.ofVectorSpace ℂ B.b
  obtain ⟨t,ht,he⟩ := cartan_coefficient μ d
  refine ⟨t.comp (R.topMap b),?_,?_,fun x ↦ ?_⟩
  · intro l hl
    rw [LinearMap.comp_apply,R.leading_symbol b ht l hl.le]
    exact ht.pullback R.cartanProjection l hl
  · have h0 : R.topMap b z.val = 0 := by
      ext ν
      exact (R.top_central b ν R.canonical z).trans (hz ν)
    rw [LinearMap.comp_apply,h0,map_zero]
  have h := R.leading_symbol b ht (List.replicate d x) (by simp)
  simp only [word,List.map_replicate,List.prod_replicate,generatorSymbol,LinearMap.comp_apply,
    he] at h
  exact h

end Flag.Roots
end BMSZ.Counting.Continuation.AV
