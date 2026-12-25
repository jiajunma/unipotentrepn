import CombUnipotent.Classical.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.NormNum

/-!
# The Howe space and the two moment maps

The signs of the two classical spaces are opposite. Linear maps go from the
target of theta lifting to its source. The adjoint is for complex bilinear forms
as in (4.10). It is complex linear, and taking two adjoints gives a minus sign.

The corrected polarization is the -i eigenspace on Hom. Its elements reverse
the grading while their bilinear adjoints preserve it, giving (4.12).
-/

noncomputable section

open Complex

namespace BMSZ.ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (C : ClassicalSpace V) (D : ClassicalSpace W)

/-- The relation between the two pairs of signs in (4.1). -/
structure IsHoweDual : Prop where
  ε_eq : D.ε = -C.ε
  d_eq : D.d = -C.d

theorem IsHoweDual.symm {C : ClassicalSpace V} {D : ClassicalSpace W} (h : C.IsHoweDual D) :
    D.IsHoweDual C :=
  ⟨by rw [h.ε_eq, neg_neg], by rw [h.d_eq, neg_neg]⟩

/-- The operator d L' φ L⁻¹ simplifies to L' φ L since L² = d. -/
def homL : Module.End ℂ (V →ₗ[ℂ] W) where
  toFun f := D.L.comp (f.comp C.L)
  map_add' f g := by ext x; simp
  map_smul' a f := by ext x; simp

theorem homL_apply (f : V →ₗ[ℂ] W) (x : V) : C.homL D f x = D.L (f (C.L x)) := rfl

theorem homL_sq (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    C.homL D (C.homL D f) = -f := by
  ext x
  rw [homL_apply, homL_apply, C.L_sq, D.L_sq, map_smul, smul_smul,
    hd.d_eq, neg_mul, C.d_sq, neg_one_smul, LinearMap.neg_apply]

/-- In terms of the two gradings, L on Hom always has the same phase. -/
theorem homL_apply_grading (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) (x : V) :
    C.homL D f x = I • D.S (f (C.S x)) := by
  have hphase : phase D.d * phase C.d = I := by
    rw [hd.d_eq]
    rcases C.d_cases with h | h <;> rw [h] <;> norm_num [phase]
  rw [homL_apply, C.L_eq_phase_S, D.L_eq_phase_S, map_smul, map_smul, smul_smul, hphase]

/-- Annihilation polarization for the Heisenberg central character exp(i t). -/
def polarization : Submodule ℂ (V →ₗ[ℂ] W) :=
  LinearMap.ker (C.homL D - (-I) • LinearMap.id)

theorem mem_polarization_iff_eigen (f : V →ₗ[ℂ] W) :
    f ∈ C.polarization D ↔ C.homL D f = (-I) • f := by
  rw [polarization, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- The creation operators span the +i eigenspace. -/
def creation : Submodule ℂ (V →ₗ[ℂ] W) :=
  LinearMap.ker (C.homL D - I • LinearMap.id)

theorem mem_creation_iff_eigen (f : V →ₗ[ℂ] W) :
    f ∈ C.creation D ↔ C.homL D f = I • f := by
  rw [creation, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- The two eigenspaces split Hom as in the corrected (4.11). -/
theorem isCompl_polarization_creation (hd : C.IsHoweDual D) :
    IsCompl (C.polarization D) (C.creation D) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro f hx hy
    have he := ((C.mem_polarization_iff_eigen D f).mp hx).symm.trans
      ((C.mem_creation_iff_eigen D f).mp hy)
    have hn : -I - I ≠ 0 := by
      rw [sub_eq_add_neg, ← neg_add, ← two_mul]
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero I_ne_zero)
    exact (smul_eq_zero.mp (show (-I - I) • f = 0 by
      rw [sub_smul, he, sub_self])).resolve_left hn
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro f
    refine ⟨(2 : ℂ)⁻¹ • (f + I • C.homL D f), (2 : ℂ)⁻¹ • (f - I • C.homL D f), ?_, ?_, ?_⟩
    · apply (C.polarization D).smul_mem
      rw [mem_polarization_iff_eigen, map_add, map_smul, homL_sq C D hd, smul_neg,
        neg_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, neg_add, neg_neg, add_comm]
    · apply (C.creation D).smul_mem
      rw [mem_creation_iff_eigen, map_sub, map_smul, homL_sq C D hd, smul_neg,
        sub_neg_eq_add, smul_sub, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

theorem mem_polarization_iff (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    f ∈ C.polarization D ↔ ∀ x, D.S (f x) = -f (C.S x) := by
  rw [mem_polarization_iff_eigen]
  constructor
  · intro h x
    have hx := DFunLike.congr_fun h (C.S x)
    rw [C.homL_apply_grading D hd, C.S_sq, LinearMap.smul_apply, neg_smul, ← smul_neg] at hx
    exact smul_right_injective W I_ne_zero hx
  · intro h
    ext x
    rw [C.homL_apply_grading D hd, h, C.S_sq, smul_neg, LinearMap.smul_apply, neg_smul]

/-- The sign of the first formula in (4.12) in the original L coordinates. -/
theorem mem_polarization_iff_L (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    f ∈ C.polarization D ↔ ∀ x, f (C.L x) = (I * C.d) • D.L (f x) := by
  rw [mem_polarization_iff_eigen]
  constructor
  · intro h x
    have hx := DFunLike.congr_fun h (C.L x)
    rw [homL_apply, C.L_sq, map_smul, map_smul, LinearMap.smul_apply] at hx
    rw [← smul_smul, hx, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  · intro h
    ext x
    rw [homL_apply, h, map_smul, D.L_sq, smul_smul, hd.d_eq, mul_neg, mul_assoc,
      C.d_sq, mul_one, LinearMap.smul_apply]

theorem form_ext_right {a b : V} (h : ∀ x, C.B x a = C.B x b) : a = b := by
  apply sub_eq_zero.mp
  apply C.nondegenerate.2
  intro x
  rw [map_sub, h x, sub_self]

private theorem form_ext_left {a b : V} (h : ∀ x, C.B a x = C.B b x) : a = b := by
  apply sub_eq_zero.mp
  apply C.nondegenerate.1
  intro x
  rw [LinearMap.BilinForm.sub_left, h x, sub_self]

section Adjoint

variable [FiniteDimensional ℂ V]

/-- The adjoint (4.10), obtained by transporting the transpose along the
identifications with the dual spaces in the second slot of the two forms. -/
def bilAdjoint : (V →ₗ[ℂ] W) →ₗ[ℂ] (W →ₗ[ℂ] V) where
  toFun f := (C.B.flip.toDual C.nondegenerate.flip).symm.toLinearMap.comp
    (f.dualMap.comp D.B.flip)
  map_add' f g := by
    simp only [LinearMap.dualMap_def, map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' a f := by
    simp only [LinearMap.dualMap_def, map_smul, RingHom.id_apply,
      LinearMap.smul_comp, LinearMap.comp_smul]

theorem bilAdjoint_spec (f : V →ₗ[ℂ] W) (x : V) (y : W) :
    C.B x (C.bilAdjoint D f y) = D.B (f x) y :=
  LinearMap.BilinForm.apply_toDual_symm_apply (B := C.B.flip)
    (hB := C.nondegenerate.flip) (f.dualMap (D.B.flip y)) x

theorem bilAdjoint_unique (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V)
    (hg : ∀ x y, D.B (f x) y = C.B x (g y)) : g = C.bilAdjoint D f := by
  ext y
  exact C.form_ext_right fun x ↦ (hg x y).symm.trans (C.bilAdjoint_spec D f x y).symm

/-- For opposite symmetry types, moving the adjoint across the other slot
introduces a minus sign. -/
theorem bilAdjoint_spec_left (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) (y : W) (x : V) :
    C.B (C.bilAdjoint D f y) x = -D.B y (f x) := by
  rw [C.B_swap x, C.bilAdjoint_spec, D.B_swap y, hd.ε_eq, ← mul_assoc, mul_neg,
    C.ε_sq, neg_one_mul]

theorem bilAdjoint_bilAdjoint [FiniteDimensional ℂ W] (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    D.bilAdjoint C (C.bilAdjoint D f) = -f := by
  ext x
  apply D.form_ext_right
  intro y
  rw [D.bilAdjoint_spec, C.bilAdjoint_spec_left D hd, LinearMap.neg_apply, map_neg]

/-- The corrected adjoint condition (4.12) expressed in the normalized gradings. -/
theorem mem_polarization_iff_adjoint (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    f ∈ C.polarization D ↔ ∀ y, C.S (C.bilAdjoint D f y) = C.bilAdjoint D f (D.S y) := by
  rw [C.mem_polarization_iff D hd]
  constructor
  · intro h y
    apply C.form_ext_right
    intro x
    calc
      C.B x (C.S (C.bilAdjoint D f y)) = C.d * C.B (C.S x) (C.bilAdjoint D f y) := by
        rw [C.S_move, ← mul_assoc, C.d_sq, one_mul]
      _ = C.B x (C.bilAdjoint D f (D.S y)) := by
        have hx : f (C.S x) = -D.S (f x) := by rw [h, neg_neg]
        rw [C.bilAdjoint_spec, hx, LinearMap.BilinForm.neg_left, D.S_move, hd.d_eq,
          neg_mul, neg_neg, ← mul_assoc, C.d_sq, one_mul, C.bilAdjoint_spec]
  · intro h x
    apply D.form_ext_left
    intro y
    rw [D.S_move, ← C.bilAdjoint_spec, ← h, LinearMap.BilinForm.neg_left,
      ← C.bilAdjoint_spec, C.S_move, hd.d_eq, neg_mul]

/-- The adjoint formula in (4.12) uses the opposite sign. -/
theorem bilAdjoint_L (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) (hf : f ∈ C.polarization D)
    (y : W) : C.L (C.bilAdjoint D f y) = -(I * C.d) • C.bilAdjoint D f (D.L y) := by
  have ha := (C.mem_polarization_iff_adjoint D hd f).mp hf
  have he : -(I * C.d) * phase D.d = phase C.d := by
    rw [hd.d_eq]
    rcases C.d_cases with h | h <;> rw [h] <;> norm_num [phase, I_mul_I]
  rw [C.L_eq_phase_S, D.L_eq_phase_S, ha, map_smul, smul_smul, he]

/-- The first moment map of (4.13), viewed in End(V). -/
def momentLeft (f : V →ₗ[ℂ] W) : Module.End ℂ V := (C.bilAdjoint D f).comp f

/-- The second moment map of (4.13), viewed in End(W). -/
def momentRight (f : V →ₗ[ℂ] W) : Module.End ℂ W := f.comp (C.bilAdjoint D f)

theorem momentLeft_mem_p (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) (hf : f ∈ C.polarization D) :
    C.momentLeft D f ∈ C.p := by
  have ha := (C.mem_polarization_iff_adjoint D hd f).mp hf
  have hs := (C.mem_polarization_iff D hd f).mp hf
  constructor
  · intro x y
    unfold momentLeft
    rw [LinearMap.comp_apply, LinearMap.comp_apply, C.bilAdjoint_spec_left D hd,
      C.bilAdjoint_spec, neg_add_cancel]
  · intro x
    unfold momentLeft
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ha, hs, map_neg]

theorem momentRight_mem_p (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) (hf : f ∈ C.polarization D) :
    C.momentRight D f ∈ D.p := by
  have ha := (C.mem_polarization_iff_adjoint D hd f).mp hf
  have hs := (C.mem_polarization_iff D hd f).mp hf
  constructor
  · intro x y
    unfold momentRight
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← C.bilAdjoint_spec,
      C.bilAdjoint_spec_left D hd, neg_add_cancel]
  · intro x
    unfold momentRight
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hs, ha]

end Adjoint

end BMSZ.ClassicalSpace
