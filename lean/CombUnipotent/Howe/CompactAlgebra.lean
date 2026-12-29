import CombUnipotent.Classical.Howe
import CombUnipotent.Analysis.BalancedVacuumPolar

/-!
# The real matrix space for the full compact group

The matrices commute with both the real or quaternionic structure and
the Cartan operator. On these matrices the bilinear adjoint is also the
adjoint for the positive Hermitian form. The unitary elements recover
the entire compact group, without choosing a connected component.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

def compactMatrices : Submodule ℝ (End ℂ V) where
  carrier := {a | C.IsReal a ∧ ∀ x, C.L (a x) = a (C.L x)}
  zero_mem' := ⟨fun x ↦ by simp, fun x ↦ by simp⟩
  add_mem' := by
    rintro a b ⟨ha, h⟩ ⟨hb, k⟩
    exact ⟨fun x ↦ by simp [ha x, hb x], fun x ↦ by simp [h, k]⟩
  smul_mem' := by
    rintro t a ⟨ha, h⟩
    rw [← IsScalarTower.algebraMap_smul ℂ]
    refine ⟨fun x ↦ ?_, fun x ↦ by simp [h]⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smulₛₗ, ha x]
    simp

theorem compactMatrices_one : 1 ∈ C.compactMatrices := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

variable {C} {a b : End ℂ V}

theorem compactMatrices_mul (ha : a ∈ C.compactMatrices) (hb : b ∈ C.compactMatrices) :
    a * b ∈ C.compactMatrices :=
  ⟨fun x ↦ (ha.1 (b x)).trans (congrArg a (hb.1 x)),
   fun x ↦ (ha.2 (b x)).trans (congrArg a (hb.2 x))⟩

theorem compact_in_matrices (k : C.compactGroup) : k.val.toLinearMap ∈ C.compactMatrices :=
  ⟨k.prop.1.2, k.prop.2⟩

theorem compactMatrices_inv {e : V ≃ₗ[ℂ] V} (h : e.toLinearMap ∈ C.compactMatrices) :
    e.symm.toLinearMap ∈ C.compactMatrices :=
  ⟨(centralizing C.J).inv_mem h.1, (centralizing C.L).inv_mem h.2⟩

variable (C)

theorem L_surj : Function.Surjective C.L :=
  fun x ↦ ⟨C.d • C.L x, by rw [map_smul, C.L_sq, smul_smul, C.d_sq, one_smul]⟩

theorem compact_unitary_iff (e : V ≃ₗ[ℂ] V) :
    e ∈ C.compactGroup ↔ e.toLinearMap ∈ C.compactMatrices ∧
      ∀ x y, C.h (e x) (e y) = C.h x y := by
  constructor
  · intro he
    exact ⟨compact_in_matrices ⟨e, he⟩, (C.mem_compactGroup.mp he).2⟩
  rintro ⟨⟨hj, hl⟩, hh⟩
  refine ⟨⟨?_, hj⟩, hl⟩
  intro x y
  obtain ⟨u, rfl⟩ := C.L_surj x
  obtain ⟨v, rfl⟩ := C.J_surjective y
  change C.B (e.toLinearMap _) (e.toLinearMap _) = _
  rw [← hl, ← hj v]
  exact hh u v

variable {C} [FiniteDimensional ℂ V]

theorem compactMatrices_adjoint (ha : a ∈ C.compactMatrices) :
    C.bilAdjoint C a ∈ C.compactMatrices := by
  constructor
  · intro y
    refine C.form_ext_right fun x ↦ ?_
    obtain ⟨v, rfl⟩ := C.J_surjective x
    rw [C.B_J, C.bilAdjoint_spec, C.bilAdjoint_spec, ← ha.1 v, C.B_J]
  · intro y
    refine C.form_ext_right fun x ↦ ?_
    obtain ⟨v, rfl⟩ := C.L_surj x
    rw [C.B_L, C.bilAdjoint_spec, C.bilAdjoint_spec, ← ha.2, C.B_L]

theorem compact_adjoint_h (ha : a ∈ C.compactMatrices) (x y : V) :
    C.h (a x) y = C.h x (C.bilAdjoint C a y) := by
  rw [h, h, ha.2, (compactMatrices_adjoint ha).1 y, C.bilAdjoint_spec]

theorem compact_gram (ha : a ∈ C.compactMatrices) (x y : V) :
    C.h x ((C.bilAdjoint C a * a) y) = C.h (a x) (a y) :=
  (compact_adjoint_h ha x (a y)).symm

theorem compact_gram_symm (ha : a ∈ C.compactMatrices) (x y : V) :
    C.h ((C.bilAdjoint C a * a) x) y = C.h x ((C.bilAdjoint C a * a) y) := by
  rw [← C.h_conj y, compact_gram ha, compact_gram ha, C.h_conj]

end BMSZ.ClassicalSpace
