import CombUnipotent.CountingProof.DualModels
import CombUnipotent.CountingProof.DualExpDeterminant
import CombUnipotent.Classical.RealForm

/-! # The group before taking the scalar quotient

It is the full linear group, the symplectic group, or the special
orthogonal group. Only the complex bilinear form enters. When
the form comes from an existing classical space, this construction
agrees with its complex isometry group with the indicated determinant
condition.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def linearGroup (D : Model n f V) : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | (∀ x y, D.B (g x) (g y) = D.B x y) ∧
    (formKind f = .orthogonal → LinearEquiv.det g = 1)}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ map_one _⟩
  mul_mem' := by
    intro g k hg hk
    exact ⟨fun x y ↦ (hg.1 (k x) (k y)).trans (hk.1 x y), fun h ↦
      by rw [map_mul, hg.2 h, hk.2 h, one_mul]⟩
  inv_mem' := by
    intro g hg
    refine ⟨fun x y ↦ ?_, fun h ↦ by rw [map_inv, hg.2 h, inv_one]⟩
    change D.B (g.symm x) (g.symm y) = _
    rw [← hg.1 (g.symm x) (g.symm y), g.apply_symm_apply, g.apply_symm_apply]

theorem linearGroup_gl (D : Model n f V) (h : formKind f = .linear) : linearGroup D = ⊤ := by
  apply top_unique
  intro g _
  refine ⟨fun x y ↦ ?_, fun t ↦ by rw [h] at t; cases t⟩
  rw [D.linear h]
  rfl

theorem linearGroup_sp (D : Model n f V) (h : formKind f = .alternating) (g : V ≃ₗ[ℂ] V) :
    g ∈ linearGroup D ↔ ∀ x y, D.B (g x) (g y) = D.B x y :=
  ⟨fun hg ↦ hg.1, fun hg ↦ ⟨hg, fun t ↦ by rw [h] at t; cases t⟩⟩

theorem linearGroup_so (D : Model n f V) (h : formKind f = .orthogonal) (g : V ≃ₗ[ℂ] V) :
    g ∈ linearGroup D ↔ (∀ x y, D.B (g x) (g y) = D.B x y) ∧ LinearEquiv.det g = 1 :=
  ⟨fun hg ↦ ⟨hg.1, hg.2 h⟩, fun hg ↦ ⟨hg.1, fun _ ↦ hg.2⟩⟩

theorem linearGroup_classical (D : Model n f V) (C : BMSZ.ClassicalSpace V) (h : D.B = C.B)
    (g : V ≃ₗ[ℂ] V) :
    g ∈ linearGroup D ↔ g ∈ C.isometryGroup ∧
      (formKind f = .orthogonal → LinearEquiv.det g = 1) := by
  change ((∀ x y, D.B (g x) (g y) = D.B x y) ∧ _) ↔ _
  rw [h]
  rfl

section Exponential

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]

theorem linearExp_mem (D : Model n f U) {X : Module.End ℂ U} (hx : X ∈ lie D) :
    linearExp X ∈ linearGroup D := by
  have h := (mem_lie D X).mp hx
  refine ⟨exp_preserves h, fun ho ↦ Units.ext ?_⟩
  rw [LinearEquiv.coe_det, exp_det_one (D.orthogonal ho).1 h]
  rfl

end Exponential

end BMSZ.Counting.DualGroup
