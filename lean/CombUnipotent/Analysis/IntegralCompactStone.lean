import CombUnipotent.Analysis.IntegralCycleDomain
import CombUnipotent.Analysis.OpenCellGeometryKernels

/-! # Polynomial separation on the compact image of a matrix cover -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

variable {ι K : Type*} (a : K → ι → ℂ) (j : ι → ι)
  (hj : ∀ i k, a k (j i) = conj (a k i))

include hj in
theorem conjugate (p : MvPolynomial ι ℂ) :
    ∃ q : MvPolynomial ι ℂ, ∀ k, eval (a k) q = conj (eval (a k) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C (conj c),fun _ ↦ by simp⟩
  | add p q h g =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := g
    exact ⟨u+v,fun k ↦ by rw [map_add,hu,hv,map_add,map_add]⟩
  | mul_X p i h =>
    obtain ⟨u,hu⟩ := h
    exact ⟨u*X (j i),fun k ↦ by rw [map_mul,hu,eval_X,hj,map_mul,map_mul,eval_X]⟩

def algebra (j : ι → ι) (hj : ∀ i k, a k (j i) = conj (a k i)) : StarSubalgebra ℂ C(Set.range a,ℂ) where
  carrier := {f | ∃ p : MvPolynomial ι ℂ, ∀ x : Set.range a, eval x.val p = f x}
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun x ↦ by rw [map_add,hp,hq]; rfl⟩
  mul_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q,fun x ↦ by rw [map_mul,hp,hq]; rfl⟩
  algebraMap_mem' c := ⟨C c,fun x ↦ eval_C c⟩
  star_mem' := by
    rintro f ⟨p,hp⟩
    obtain ⟨q,hq⟩ := conjugate a j hj p
    refine ⟨q,?_⟩
    rintro ⟨_,k,rfl⟩
    exact (hq k).trans (congrArg conj (hp ⟨_,Set.mem_range_self k⟩))

theorem separates : (algebra a j hj).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ y.val i := by
    by_contra! h
    exact hxy (Subtype.ext (funext h))
  let f : C(Set.range a,ℂ) :=
    ⟨fun z ↦ z.val i,(continuous_apply i).comp continuous_subtypeVal⟩
  exact ⟨f,⟨f,⟨X i,fun z ↦ eval_X i⟩,rfl⟩,hi⟩

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
