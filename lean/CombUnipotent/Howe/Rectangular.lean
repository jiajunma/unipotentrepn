import CombUnipotent.Howe.HomAction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Centralizers on a rectangular Howe space

On either grading block of the domain all rank one operators supported
on that block belong to the complex span of the compact group. Evaluating
an equivariant operator on one column therefore computes it on the entire
block. A zero grading block is allowed.
-/

noncomputable section
namespace BMSZ.Howe
open Module

def Centralizes {E : Type*} [AddCommGroup E] [Module ℂ E]
    (G : Set (End ℂ E)) (T : End ℂ E) : Prop :=
  ∀ g ∈ G, ∀ f, T (g f) = g (T f)

end BMSZ.Howe

namespace BMSZ.ClassicalSpace
open Module BMSZ.Howe Complex

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} [FiniteDimensional ℂ V]
  {T : End ℂ (V →ₗ[ℂ] W)}

theorem centralizes_pre (h : Centralizes (C.preHowe W) T) (a : End ℂ V)
    (ha : a ∈ C.centralizerL) (f : V →ₗ[ℂ] W) : T (f.comp a) = (T f).comp a := by
  rw [← C.compact_complex_span] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨k, rfl⟩ := ha
    exact h _ (Set.mem_range_self (f := fun k : C.compactGroup ↦
      (howeAction (k.val, (1 : W ≃ₗ[ℂ] W))).toLinearMap) k⁻¹) f
  | zero => simp
  | add a b _ _ ha hb => rw [LinearMap.comp_add, map_add, ha, hb, LinearMap.comp_add]
  | smul c a _ ha => rw [LinearMap.comp_smul, map_smul, ha, LinearMap.comp_smul]

theorem rectangular_block (h : Centralizes (C.preHowe W) T) (s : ℂ) (hs : s * s = 1) :
    ∃ A : End ℂ W, ∀ (f : V →ₗ[ℂ] W) x, T f (x + s • C.S x) = A (f (x + s • C.S x)) := by
  let P : End ℂ V := 1 + s • C.S
  change ∃ A : End ℂ W, ∀ (f : V →ₗ[ℂ] W) x, T f (P x) = A (f (P x))
  by_cases hz : ∀ x, P x = 0
  · exact ⟨0, fun f x ↦ by rw [hz, map_zero]; rfl⟩
  obtain ⟨v, hv⟩ := not_forall.mp hz
  obtain ⟨φ, he⟩ := Projective.exists_dual_eq_one ℂ hv
  let ψ := φ.comp P
  have ev : ψ v = 1 := he
  let A : End ℂ W := {
    toFun := fun y ↦ T (ψ.smulRight y) v
    map_add' := fun a b ↦ by
      rw [show ψ.smulRight (a + b) = ψ.smulRight a + ψ.smulRight b by
        ext; simp [smul_add], map_add, LinearMap.add_apply]
    map_smul' := fun c a ↦ by
      rw [show ψ.smulRight (c • a) = c • ψ.smulRight a by
        ext y; exact smul_comm (ψ y) c a, map_smul, LinearMap.smul_apply]; rfl }
  refine ⟨A, fun f x ↦ ?_⟩
  have right (y : V) : P (C.S y) = s • P y := by
    change C.S y + s • C.S (C.S y) = s • (y + s • C.S y)
    rw [C.S_sq, smul_add, smul_smul, hs, one_smul, add_comm]
  have left : C.S (P x) = s • P x := by
    rw [← right]
    change C.S (x + s • C.S x) = C.S x + s • C.S (C.S x)
    rw [map_add, map_smul]
  let b : End ℂ V := ψ.smulRight (P x)
  have hb : b ∈ C.centralizerL := by
    intro y
    rw [C.L_eq_phase_S, C.L_eq_phase_S, map_smul]
    change phase C.d • C.S (ψ y • P x) = phase C.d • (φ (P (C.S y)) • P x)
    rw [map_smul, left, right, map_smul, smul_eq_mul, mul_comm s, mul_smul]
    rfl
  have eq : f.comp b = ψ.smulRight (f (P x)) := by
    ext y
    exact map_smul f (ψ y) _
  have e := DFunLike.congr_fun (centralizes_pre h b hb f) v
  rw [eq, LinearMap.comp_apply, show b v = P x by
    change ψ v • P x = _
    rw [ev, one_smul]] at e
  exact e.symm

theorem rectangular_pre (h : Centralizes (C.preHowe W) T) (hd : C.IsHoweDual D) (z : ℂ) :
    ∃ A : End ℂ W, ∀ f, C.homL D f = z • f → T f = A.comp f := by
  obtain ⟨a, ha⟩ := rectangular_block h 1 (one_mul _)
  obtain ⟨b, hb⟩ := rectangular_block h (-1) (by norm_num)
  let R : End ℂ W := (I⁻¹ * z) • D.S
  refine ⟨(2 : ℂ)⁻¹ • (a.comp (1 + R) + b.comp (1 - R)), ?_⟩
  intro f hf
  ext x
  have e : f (C.S x) = R (f x) := by
    have h₀ := DFunLike.congr_fun hf x
    rw [C.homL_apply_grading D hd, LinearMap.smul_apply] at h₀
    apply_fun D.S at h₀
    rw [map_smul, D.S_sq, map_smul] at h₀
    change _ = (I⁻¹ * z) • D.S (f x)
    rw [← smul_smul, ← h₀, inv_smul_smul₀ I_ne_zero]
  have ep := ha f x
  have em := hb f x
  rw [one_smul, map_add (T f), map_add f, e] at ep
  rw [neg_one_smul, ← sub_eq_add_neg, map_sub (T f), map_sub f, e] at em
  change T f x = (2 : ℂ)⁻¹ • (a (f x + R (f x)) + b (f x - R (f x)))
  rw [← ep, ← em, add_add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

end BMSZ.ClassicalSpace
