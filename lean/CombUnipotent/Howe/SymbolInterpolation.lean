import CombUnipotent.Howe.SymbolRegular
import CombUnipotent.Annihilator.WordPolarization

/-! # Interpolation on the complement of the root hyperplanes -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module LieAlgebra
open scoped Classical

namespace Powers

theorem factor_mem {A : Type} [CommRing A] [Algebra ℂ A] (V : Submodule ℂ A)
    (x y w : A) (k : ℕ) (h : ∀ n : ℕ, w * (x + n • y)^(k+1) ∈ V) :
    w * (x^k * y) ∈ V := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).mp
  intro t ht
  rw [mul_comm (x^k)]
  exact one_factor (t.comp (LinearMap.mul ℂ A w)) x y k
    (fun n ↦ (V.mem_dualAnnihilator _).mp ht _ (h n))

end Powers

namespace Flag.Roots
variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Pullback of a functional on the Cartan to the whole Lie algebra. -/
def cartanForms : B.Weight →ₗ[ℂ] Dual ℂ D.L where
  toFun ν := ν.comp R.cartanProjection
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem regular_interpolation (V : Submodule ℂ (D.L → ℂ)) (w : D.L → ℂ) (k : ℕ)
    (h : ∀ ν : B.Weight, R.RegularWeight ν → w * (⇑(R.cartanForms ν) : D.L → ℂ)^k ∈ V)
    (μ : B.Weight) : w * (⇑(R.cartanForms μ) : D.L → ℂ)^k ∈ V := by
  let δ : B.Weight := ∑ b ∈ R.positive, b
  let bad := Finset.univ.image (fun a : R.positive ↦ -μ (R.coroot a.val) / δ (R.coroot a.val))
  have hr (t : ℂ) (ht : t ∉ bad) : R.RegularWeight (μ + t • δ) := by
    intro b hb hz
    rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,add_comm] at hz
    exact ht (Finset.mem_image.mpr ⟨⟨b,hb⟩,Finset.mem_univ _,
      ((eq_div_iff (R.positive_sum_regular b hb)).mpr
        (eq_neg_of_add_eq_zero_left hz)).symm⟩)
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).mp
  intro f hf
  obtain ⟨p,hp⟩ := Powers.line_polynomial (⇑(R.cartanForms μ) : D.L → ℂ)
    (⇑(R.cartanForms δ) : D.L → ℂ) k (f.comp (LinearMap.mul ℂ _ w))
  have he : p = 0 := by
    apply p.eq_of_infinite_eval_eq
    apply (bad.finite_toSet.infinite_compl).mono
    intro t ht
    change p.eval t = Polynomial.eval t 0
    rw [hp,Polynomial.eval_zero]
    have hu := h _ (hr t ht)
    rw [map_add,map_smul] at hu
    exact (V.mem_dualAnnihilator _).mp hf _ hu
  have hz := hp 0
  rw [he,Polynomial.eval_zero,zero_smul,add_zero] at hz
  exact hz.symm

end Flag.Roots
end BMSZ.Counting.Continuation.AV
