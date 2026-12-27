import CombUnipotent.Classical.RealForm
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Polar decomposition for a real isometry group -/

noncomputable section
namespace BMSZ.ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

/-- The complex structure or grading L, as a point of the real group. -/
def inverter : C.realGroup :=
  ⟨{ C.L with
      invFun := fun x ↦ C.d • C.L x
      left_inv := fun x ↦ by change C.d • C.L (C.L x) = x; rw [C.L_sq, smul_smul, C.d_sq, one_smul]
      right_inv := fun x ↦ by change C.L (C.d • C.L x) = x; rw [map_smul, C.L_sq, smul_smul, C.d_sq, one_smul] },
    C.B_L, C.comm⟩

theorem inverter_compact : C.inverter.val ∈ C.compactGroup :=
  ⟨C.inverter.property, fun _ ↦ rfl⟩

/-- A real isometry symmetric for the positive form is reversed by L. -/
theorem inverter_conj (a : C.realGroup) (ha : ∀ x y, C.h (a.val x) y = C.h x (a.val y)) :
    C.inverter * a * C.inverter⁻¹ = a⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change a.val (C.L (a.val x)) = C.L x
  apply sub_eq_zero.mp
  refine C.nondegenerate.1 _ fun z ↦ ?_
  obtain ⟨y,rfl⟩ := a.val.surjective z
  obtain ⟨v,rfl⟩ := C.J_surjective y
  rw [LinearMap.map_sub₂, a.property.1, ← a.property.2 v]
  exact sub_eq_zero.mpr (ha x v)

/-- In group coordinates, this is g* g for the positive Hermitian form. -/
def polarGram (g : C.realGroup) : C.realGroup :=
  C.inverter⁻¹ * g⁻¹ * C.inverter * g

theorem polarGram_h (g : C.realGroup) (x y : V) :
    C.h ((C.polarGram g).val x) y = C.h (g.val x) (g.val y) := by
  change C.B (C.inverter.val (C.inverter.val.symm (g.val.symm (C.L (g.val x))))) (C.J y) =
    C.B (C.L (g.val x)) (C.J (g.val y))
  rw [LinearEquiv.apply_symm_apply, g.property.2 y, ← g.property.1 _ (C.J y),
    LinearEquiv.apply_symm_apply]

theorem polarGram_symmetric (g : C.realGroup) (x y : V) :
    C.h ((C.polarGram g).val x) y = C.h x ((C.polarGram g).val y) := by
  rw [C.polarGram_h, ← C.h_conj ((C.polarGram g).val y) x, C.polarGram_h, C.h_conj]

/-- The norm on a classical space constructed from B, J, L. -/
@[instance_reducible] def polarInner : InnerProductSpace.Core ℂ V where
  inner x y := C.h y x
  conj_inner_symm x y := C.h_conj x y
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · subst x
      change 0 ≤ (C.h 0 0).re
      simp [h]
    · exact (C.h_pos hx).le
  add_left x y z := by simp [h]
  smul_left x y r := by simp [h]
  definite x hx := by
    by_contra hn
    have hh := C.h_pos hn
    rw [hx, Complex.zero_re] at hh
    exact lt_irrefl _ hh

variable [FiniteDimensional ℂ V]

theorem polar_spectrum (g : C.realGroup) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
      (d : Fin (Module.finrank ℂ V) → ℝ), (∀ i, 0 < d i) ∧
        ∀ i, (C.polarGram g).val (b i) = (d i : ℂ) • b i := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  have hs : (C.polarGram g).val.toLinearMap.IsSymmetric :=
    fun x y ↦ (C.polarGram_symmetric g y x).symm
  let b := (hs.eigenvectorBasis rfl).toBasis
  let d := hs.eigenvalues rfl
  have he (i) : (C.polarGram g).val (b i) = (d i : ℂ) • b i :=
    hs.apply_eigenvectorBasis rfl i
  refine ⟨b,d,fun i ↦ ?_,he⟩
  have hn : g.val (b i) ≠ 0 := (map_ne_zero_iff g.val g.val.injective).mpr (b.ne_zero i)
  have hp := C.h_pos hn
  rw [← C.polarGram_h, he, h, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hp
  exact pos_of_mul_pos_left hp (C.h_pos (b.ne_zero i)).le

end BMSZ.ClassicalSpace
