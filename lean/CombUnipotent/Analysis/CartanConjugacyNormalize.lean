import CombUnipotent.Analysis.CartanConjugacyIntertwiner

/-!
# The positive normalizing operator of an injective intertwiner
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Conjugacy

open RootDensity ClassicalSpace Module Real

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V)

def gram (p : End ℂ V) : End ℂ V := (adj C p).comp p

theorem gram_apply (p : End ℂ V) (x y : V) : C.h (gram C p x) y = C.h (p x) (p y) :=
  adj_left C p (p x) y

theorem gram_sym (p : End ℂ V) : Symmetric C (gram C p) := by
  intro x y
  rw [gram_apply,← C.h_conj (gram C p y) x,gram_apply,C.h_conj]

structure Spectrum (p : End ℂ V) where
  b : Basis (Fin (finrank ℂ V)) ℂ V
  d : Fin (finrank ℂ V) → ℝ
  pos : ∀ i, 0 < d i
  eigen : ∀ i, gram C p (b i) = (d i : ℂ) • b i

theorem spectrum {p : End ℂ V} (hi : Function.Injective p) : Nonempty (Spectrum C p) := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  have hs : (gram C p).IsSymmetric := fun x y ↦ (gram_sym C p y x).symm
  let b := (hs.eigenvectorBasis rfl).toBasis
  let d := hs.eigenvalues rfl
  have he (i : Fin (finrank ℂ V)) : gram C p (b i) = (d i : ℂ) • b i :=
    hs.apply_eigenvectorBasis rfl i
  refine ⟨b,d,fun i ↦ ?_,he⟩
  have hn : p (b i) ≠ 0 := (map_ne_zero_iff p hi).mpr (b.ne_zero i)
  have hp := C.h_pos hn
  rw [← gram_apply,he,hsmul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hp
  exact pos_of_mul_pos_left hp (C.h_pos (b.ne_zero i)).le

namespace Spectrum

variable {C} {p : End ℂ V} (D : Spectrum C p)

def normalize : End ℂ V :=
  D.b.constr ℂ fun i ↦ ((√(D.d i))⁻¹ : ℂ) • D.b i

theorem normalize_basis (i) :
    D.normalize (D.b i) = ((√(D.d i))⁻¹ : ℂ) • D.b i := by simp [normalize]

theorem eigen_change (i) {x : V} (hx : gram C p x = (D.d i : ℂ) • x) :
    D.normalize x = ((√(D.d i))⁻¹ : ℂ) • x := by
  refine transport_eigen D.b (gram C p) D.normalize (fun j ↦ (D.d j : ℂ))
    (fun j ↦ ((√(D.d j))⁻¹ : ℂ)) D.eigen D.normalize_basis ?_ hx
  intro j h
  rw [Complex.ofReal_injective h]

theorem commute (T : End ℂ V) (h : ∀ x, gram C p (T x) = T (gram C p x)) (x : V) :
    D.normalize (T x) = T (D.normalize x) := by
  suffices D.normalize.comp T = T.comp D.normalize from DFunLike.congr_fun this x
  apply D.b.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,D.normalize_basis,map_smul]
  exact D.eigen_change i (by rw [h,D.eigen,map_smul])

theorem real (h : ∀ x, gram C p (C.J x) = C.J (gram C p x)) (x : V) :
    D.normalize (C.J x) = C.J (D.normalize x) := by
  suffices D.normalize.comp C.J = C.J.comp D.normalize from DFunLike.congr_fun this x
  apply D.b.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,D.normalize_basis,map_smulₛₗ]
  simp only [map_inv₀,Complex.conj_ofReal]
  exact D.eigen_change i (by rw [h,D.eigen,map_smulₛₗ,Complex.conj_ofReal])

theorem square (x : V) : D.normalize (gram C p (D.normalize x)) = x := by
  suffices D.normalize.comp ((gram C p).comp D.normalize) = LinearMap.id from
    DFunLike.congr_fun this x
  apply D.b.ext
  intro i
  simp only [LinearMap.comp_apply,D.normalize_basis,map_smul,D.eigen,smul_smul,LinearMap.id_apply]
  have h : (D.d i : ℂ) = (√(D.d i) : ℂ) * (√(D.d i) : ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (D.pos i).le]
  have hne : (√(D.d i) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (D.pos i)).ne'
  rw [h, inv_mul_cancel_left₀ hne, mul_inv_cancel₀ hne,one_smul]

theorem symmetric : Symmetric C D.normalize := by
  have he (i j) : C.h (D.normalize (D.b i)) (D.b j) =
      C.h (D.b i) (D.normalize (D.b j)) := by
    rw [D.normalize_basis,D.normalize_basis,hsmul,hsmul']
    simp only [map_inv₀,Complex.conj_ofReal]
    by_cases h : C.h (D.b i) (D.b j) = 0
    · rw [h,mul_zero,mul_zero]
    have h' := gram_sym C p (D.b i) (D.b j)
    rw [D.eigen,D.eigen,hsmul,hsmul',Complex.conj_ofReal] at h'
    rw [Complex.ofReal_injective (mul_right_cancel₀ h h')]
  have he' (i) (y : V) : C.h (D.normalize (D.b i)) y = C.h (D.b i) (D.normalize y) := by
    rw [← D.b.sum_repr y]
    unfold ClassicalSpace.h
    simp only [map_sum,map_smul,map_smulₛₗ]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun z ↦ _ * z) (he i j)
  intro x y
  rw [← D.b.sum_repr x]
  unfold ClassicalSpace.h
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun z ↦ _ * z) (he' i y)

theorem isometry (x y : V) : C.h (p (D.normalize x)) (p (D.normalize y)) = C.h x y := by
  rw [← gram_apply,← D.symmetric,D.square]

end Spectrum
end BMSZ.Analysis.Polar.Conjugacy
