import CombUnipotent.Howe.CompactAlgebra

/-!
# Spectral calculus for the compact matrix space

Take the positive Gram operator of any injective matrix commuting
with J and L. A real function of the eigenvalue acts on each entire
eigenspace by a real scalar, so still commutes with J and L even when
there are repeated eigenvalues.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {T a : End ℂ V}

structure MatrixSpectrum (C : ClassicalSpace V) (T : End ℂ V) where
  mem : T ∈ C.compactMatrices
  b : Basis (Fin (finrank ℂ V)) ℂ V
  d : Fin (finrank ℂ V) → ℝ
  pos : ∀ i, 0 < d i
  eigen : ∀ i, T (b i) = (d i : ℂ) • b i
  orth : ∀ i j, i ≠ j → C.h (b i) (b j) = 0

theorem gram_spectrum [FiniteDimensional ℂ V] (ha : a ∈ C.compactMatrices) (hi : Function.Injective a) :
    Nonempty (C.MatrixSpectrum (C.bilAdjoint C a * a)) := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  have hs : (C.bilAdjoint C a * a).IsSymmetric :=
    fun x y ↦ (compact_gram_symm ha y x).symm
  let b := (hs.eigenvectorBasis rfl).toBasis
  let d := hs.eigenvalues rfl
  have he (i) : (C.bilAdjoint C a * a) (b i) = (d i : ℂ) • b i :=
    hs.apply_eigenvectorBasis rfl i
  refine ⟨⟨compactMatrices_mul (compactMatrices_adjoint ha) ha, b, d, ?_, he, ?_⟩⟩
  · intro i
    have hn : a (b i) ≠ 0 := (map_ne_zero_iff a hi).mpr (b.ne_zero i)
    have hp := C.h_pos hn
    rw [← compact_gram ha, ← compact_gram_symm ha, he, h, map_smul, map_smul,
      LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hp
    exact pos_of_mul_pos_left hp (C.h_pos (b.ne_zero i)).le
  exact fun i j hij ↦ (hs.eigenvectorBasis rfl).orthonormal.inner_eq_zero (Ne.symm hij)

namespace MatrixSpectrum
variable (s : C.MatrixSpectrum T) (f : ℝ → ℝ)

def calcOp : End ℂ V := s.b.constr ℂ fun i ↦ (f (s.d i) : ℂ) • s.b i

theorem calcOp_apply (i) : s.calcOp f (s.b i) = (f (s.d i) : ℂ) • s.b i :=
  s.b.constr_basis ℂ _ i

theorem coordinate {D : End ℂ V} {c : Fin (finrank ℂ V) → ℝ}
    (hD : ∀ i, D (s.b i) = (c i : ℂ) • s.b i) (i) (x : V) :
    s.b.coord i (D x) = (c i : ℂ) * s.b.coord i x := by
  have e : (s.b.coord i).comp D = (c i : ℂ) • s.b.coord i := by
    refine s.b.ext fun j ↦ ?_
    by_cases h : j = i
    · subst j
      rw [LinearMap.comp_apply, hD, map_smul, LinearMap.smul_apply]
    simp [hD, Basis.coord_apply, h]
  exact DFunLike.congr_fun e x

theorem calcOp_eigen {x : V} {r : ℝ} (hx : T x = (r : ℂ) • x) :
    s.calcOp f x = (f r : ℂ) • x := by
  refine s.b.ext_elem fun i ↦ ?_
  change s.b.coord i (s.calcOp f x) = s.b.coord i ((f r : ℂ) • x)
  rw [s.coordinate (s.calcOp_apply f), map_smul, smul_eq_mul]
  have h := s.coordinate s.eigen i x
  rw [hx, map_smul, smul_eq_mul] at h
  by_cases hi : s.b.coord i x = 0
  · rw [hi, mul_zero, mul_zero]
  rw [Complex.ofReal_injective (mul_right_cancel₀ hi h)]

theorem calcOp_mem : s.calcOp f ∈ C.compactMatrices := by
  constructor
  · have e (i) : T (C.J (s.b i)) = (s.d i : ℂ) • C.J (s.b i) := by
      rw [← s.mem.1, s.eigen, map_smulₛₗ]
      simp
    intro x
    rw [← s.b.sum_repr x]
    simp only [map_sum, map_smul, map_smulₛₗ, s.calcOp_apply, s.calcOp_eigen f (e _)]
    simp
  · have e (i) : T (C.L (s.b i)) = (s.d i : ℂ) • C.L (s.b i) := by
      rw [← s.mem.2, s.eigen, map_smul]
    intro x
    rw [← s.b.sum_repr x]
    simp only [map_sum, map_smul, s.calcOp_apply, s.calcOp_eigen f (e _)]

theorem calcOp_symmetric (x y : V) :
    C.h (s.calcOp f x) y = C.h x (s.calcOp f y) := by
  let D := s.calcOp f
  let H := fun v ↦ (C.B.flip (C.J v)).comp C.L
  have first (v : V) (hv : ∀ i, C.h (D (s.b i)) v = C.h (s.b i) (D v)) (w : V) :
      C.h (D w) v = C.h w (D v) := by
    have e : (H v).comp D = H (D v) := s.b.ext hv
    exact DFunLike.congr_fun e w
  have base (i j) : C.h (D (s.b i)) (s.b j) = C.h (s.b i) (D (s.b j)) := by
    have left (u v : V) (r : ℝ) : C.h ((r : ℂ) • u) v = (r : ℂ) * C.h u v := by
      simp [h]
    have right (u v : V) (r : ℝ) : C.h u ((r : ℂ) • v) = (r : ℂ) * C.h u v := by
      rw [h, h, map_smulₛₗ, map_smul, smul_eq_mul]
      simp
    rw [show D = s.calcOp f from rfl, s.calcOp_apply, s.calcOp_apply, left, right]
    by_cases he : i = j
    · rw [he]
    rw [s.orth i j he, mul_zero, mul_zero]
  apply first y _ x
  intro i
  rw [← C.h_conj y, ← C.h_conj (D y), first (s.b i) (fun j ↦ base j i)]

end MatrixSpectrum
end BMSZ.ClassicalSpace
