import CombUnipotent.Analysis.TensorIntegral
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Operators on both factors of a completed projective tensor product -/

noncomputable section
namespace BMSZ.Analysis
open UniformSpace
open scoped TensorProduct

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]

namespace Projective

/-- Continuity into a projective tensor can be checked before taking sums. -/
theorem continuous_of_elementary (L : Projective E F →ₗ[ℂ] Projective U V)
    (h : ∀ (p : Index U) (q : Index V), ∃ (r : Index E) (s : Index F),
      ∀ x y, gauge p.val q.val (L (elementary x y)) ≤ r.val x * s.val y) : Continuous L := by
  apply topology.continuous_of_continuous_comp L
  rintro ⟨p, q⟩
  obtain ⟨r, s, hr⟩ := h p q
  refine Seminorm.continuous_of_le (continuous_projective r.property s.property) ?_
  exact (tensorGenerators r.val s.val).le_gauge ((gauge p.val q.val).comp L)
    (fun z ↦ hr z.1 z.2)

def op (A : E →L[ℂ] U) (B : F →L[ℂ] V) : Projective E F →L[ℂ] Projective U V :=
  let L : Projective E F →ₗ[ℂ] Projective U V := TensorProduct.map A.toLinearMap B.toLinearMap
  ⟨L, continuous_of_elementary L (fun p q ↦
    ⟨⟨p.val.comp A.toLinearMap, p.property.comp A.continuous⟩,
      ⟨q.val.comp B.toLinearMap, q.property.comp B.continuous⟩,
      fun x y ↦ projective_tmul p.val q.val (A x) (B y)⟩)⟩

def swap : Projective E F →L[ℂ] Projective F E :=
  let L : Projective E F →ₗ[ℂ] Projective F E := (TensorProduct.comm ℂ E F).toLinearMap
  ⟨L, continuous_of_elementary L (fun p q ↦
    ⟨q, p, fun x y ↦ (projective_tmul p.val q.val y x).trans_eq (mul_comm _ _)⟩)⟩

end Projective

namespace CompletedTensor

/-- A closed additive property follows from its restriction to pure tensors. -/
theorem induct {P : CompletedTensor E F → Prop} (z : CompletedTensor E F)
    (hc : IsClosed {a | P a}) (h : ∀ x y, P (pureTensor x y))
    (ha : ∀ x y, P x → P y → P (x + y)) : P z := by
  refine Completion.induction_on z hc ?_
  intro a
  induction a using Projective.induct with
  | h x y => exact h x y
  | ha x y hx hy => rw [Completion.coe_add]; exact ha _ _ hx hy

/-- The canonical bilinear map into the completion. -/
def pure : E →ₗ[ℂ] F →ₗ[ℂ] CompletedTensor E F :=
  LinearMap.mk₂ ℂ pureTensor
    (by intros; simp [pureTensor, Completion.coe_add]) (by intros; simp [pureTensor])
    (by intros; simp [pureTensor, Completion.coe_add]) (by intros; simp [pureTensor])

theorem ext {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [T2Space X]
    (A B : CompletedTensor E F →L[ℂ] X)
    (h : ∀ x y, A (pureTensor x y) = B (pureTensor x y)) : A = B := by
  ext z
  refine induct z (isClosed_eq A.continuous B.continuous) h ?_
  intro u v hu hv
  rw [map_add, map_add, hu, hv]

def map (A : E →L[ℂ] U) (B : F →L[ℂ] V) : CompletedTensor E F →L[ℂ] CompletedTensor U V :=
  (Projective.op A B).completion

@[simp] theorem map_pure (A : E →L[ℂ] U) (B : F →L[ℂ] V) (x y) :
    map A B (pureTensor x y) = pureTensor (A x) (B y) :=
  ContinuousLinearMap.completion_apply_coe (Projective.op A B) (Projective.elementary x y)

@[simp] theorem map_id :
    map (ContinuousLinearMap.id ℂ E) (ContinuousLinearMap.id ℂ F) =
      ContinuousLinearMap.id ℂ (CompletedTensor E F) :=
  ext _ _ fun _ _ ↦ map_pure _ _ _ _

theorem map_comp {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (A : U →L[ℂ] X) (B : V →L[ℂ] Y) (C : E →L[ℂ] U) (D : F →L[ℂ] V) :
    map (A.comp C) (B.comp D) = (map A B).comp (map C D) := by
  exact ext _ _ fun x y ↦ by simp

def swap : CompletedTensor E F →L[ℂ] CompletedTensor F E := Projective.swap.completion

@[simp] theorem swap_pure (x : E) (y : F) : swap (pureTensor x y) = pureTensor y x :=
  ContinuousLinearMap.completion_apply_coe Projective.swap (Projective.elementary x y)

@[simp] theorem swap_swap (z : CompletedTensor E F) : swap (swap z) = z := by
  refine induct (P := fun x ↦ swap (swap x) = x) z
    (isClosed_eq (swap.continuous.comp swap.continuous) continuous_id)
    (fun x y ↦ by rw [swap_pure, swap_pure]) ?_
  intro x y hx hy
  rw [map_add, map_add, hx, hy]

def comm : CompletedTensor E F ≃L[ℂ] CompletedTensor F E where
  toLinearMap := swap.toLinearMap
  invFun := swap
  left_inv := swap_swap
  right_inv := swap_swap
  continuous_toFun := swap.continuous
  continuous_invFun := swap.continuous

end CompletedTensor
end BMSZ.Analysis
