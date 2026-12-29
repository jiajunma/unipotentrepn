import CombUnipotent.Annihilator.HighestCoefficient
import Mathlib.Algebra.Polynomial.Roots

/-! # Polynomial dependence of the infinitesimal character along arbitrary lines -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

variable {ι : Type} (b : Basis ι ℂ B.b)

open Polynomial
variable (μ ν : B.Weight)

theorem borel_polynomial (l : List ι) :
    ∃ p : ℂ[X], ∀ t : ℂ, p.eval t =
      word (fun i ↦ (μ + t • ν - R.rho) (B.pr (b i))) l := by
  induction l with
  | nil => exact ⟨1,fun _ ↦ by simp [word]⟩
  | cons i l ih =>
    obtain ⟨p,hp⟩ := ih
    let H := B.pr (b i)
    refine ⟨(C (μ H) + X * C (ν H) - C (R.rho H)) * p,fun t ↦ ?_⟩
    rw [eval_mul,eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_C,eval_C,hp,word_cons,
      LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem top_polynomial (u : D.U) :
    ∃ p : ℂ[X], ∀ t : ℂ, p.eval t = R.highestCoefficient b (μ + t • ν) u := by
  have hu := (R.splitBasis b R.rho).mem_span u
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨s,m⟩,rfl⟩ := h
    obtain ⟨p,hp⟩ := R.borel_polynomial b μ ν m.toList
    refine ⟨C (if s = 0 then 1 else 0) * p,fun t ↦ ?_⟩
    rw [eval_mul,eval_C,hp,R.top_word]
  | zero => exact ⟨0,fun _ ↦ by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨p+q,fun t ↦ by rw [eval_add,hp,hq,map_add]⟩
  | smul c _ _ h =>
    obtain ⟨p,hp⟩ := h
    exact ⟨C c * p,fun t ↦ by rw [eval_mul,eval_C,hp,map_smul,smul_eq_mul]⟩

theorem character_polynomial (c : Central R) (z : Subalgebra.center ℂ D.U) :
    ∃ p : ℂ[X], ∀ t : ℂ, p.eval t = c.χ (μ + t • ν) z := by
  obtain ⟨p,hp⟩ := R.top_polynomial (Basis.ofVectorSpace ℂ B.b) μ ν z.val
  exact ⟨p,fun t ↦ (hp t).trans (R.top_central _ _ c z)⟩

end Flag.Roots
end BMSZ.Counting.Continuation.AV
