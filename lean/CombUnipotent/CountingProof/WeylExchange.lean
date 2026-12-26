import CombUnipotent.CountingProof.EtaIntertwiner
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # The exchange involution for equal bipartitions -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm

variable {I : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (Perm I) V}
open LinearMap Representation

/-- A symmetric invariant bilinear form on the symmetric-group factor. -/
structure Metric (ρ : Representation ℂ (Perm I) V) where
  B : LinearMap.BilinForm ℂ V
  nd : B.Nondegenerate
  sym : ∀ x y, B x y = B y x
  inv : ∀ p x y, B (ρ p x) (ρ p y) = B x y

namespace Metric

variable (M : Metric ρ)

theorem move (p : Perm I) (x y : V) : M.B (ρ p x) y = M.B x (ρ p⁻¹ y) := by
  rw [← M.inv p x (ρ p⁻¹ y),rep_cancel]

theorem ext {A D : Module.End ℂ V} (h : ∀ x y, M.B (A x) y = M.B (D x) y) : A = D := by
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply M.nd.1
  intro y
  rw [map_sub,LinearMap.sub_apply,h,sub_self]

variable [FiniteDimensional ℂ V]

def adj : Module.End ℂ (Module.End ℂ V) where
  toFun := M.B.leftAdjointOfNondegenerate M.nd
  map_add' A D := by
    symm
    rw [← LinearMap.BilinForm.isAdjointPair_iff_eq_of_nondegenerate]
    intro x y
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add M.B,LinearMap.add_apply,map_add,
      M.B.isAdjointPairLeftAdjointOfNondegenerate M.nd,
      M.B.isAdjointPairLeftAdjointOfNondegenerate M.nd]
  map_smul' a A := by
    symm
    rw [← LinearMap.BilinForm.isAdjointPair_iff_eq_of_nondegenerate]
    intro x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul M.B,LinearMap.smul_apply,map_smul,
      M.B.isAdjointPairLeftAdjointOfNondegenerate M.nd]
    rfl

theorem adj_eq (A : Module.End ℂ V) (x y : V) : M.B (M.adj A x) y = M.B x (A y) :=
  M.B.isAdjointPairLeftAdjointOfNondegenerate M.nd A x y

@[simp] theorem adj_adj (A : Module.End ℂ V) : M.adj (M.adj A) = A := by
  apply M.ext
  intro x y
  rw [adj_eq,M.sym,M.adj_eq,M.sym]

@[simp] theorem adj_id : M.adj LinearMap.id = LinearMap.id := by
  apply M.ext
  intro x y
  rw [adj_eq]; rfl

/-- Exchange the two halves and transpose in the symmetric invariant form. -/
def exchange : Module.End ℂ (model ρ ρ) where
  toFun F := ⟨fun s ↦ M.adj (F.val (s * swap I)),by
    intro s p q
    apply M.ext
    intro x y
    dsimp only [comp_apply]
    rw [M.move,M.adj_eq,M.adj_eq,mul_assoc,both_swap,← mul_assoc,frame_eq,
      comp_apply,comp_apply,rep_cancel,M.move]⟩
  map_add' F G := Subtype.ext (funext fun _ ↦ map_add M.adj _ _)
  map_smul' a F := Subtype.ext (funext fun _ ↦ map_smul M.adj _ _)

theorem exchange_apply (F : model ρ ρ) (s : Perm (Doubled I)) :
    (M.exchange F).val s = M.adj (F.val (s * swap I)) := rfl

@[simp] theorem involutive (F : model ρ ρ) : M.exchange (M.exchange F) = F := by
  apply Subtype.ext
  funext s
  rw [exchange_apply,exchange_apply,mul_assoc,swap_sq,mul_one,adj_adj]

variable [Fintype I]

theorem phase_switch (g : SignedPerm (Doubled I)) (s : Perm (Doubled I)) :
    phase g (s * swap I) = parity g * phase g s := by
  change phase g s true = parity g * phase g s false
  rw [← phase_prod g s,mul_assoc,phase_sq,mul_one]

theorem twist (g : SignedPerm (Doubled I)) (F : model ρ ρ) :
    M.exchange (action ρ ρ g F) = parity g • (action ρ ρ g (M.exchange F)) := by
  apply Subtype.ext
  funext s
  rw [exchange_apply,action_eval,← mul_assoc,phase_switch,map_smul]
  change _ = parity g • (action ρ ρ g (M.exchange F)).val s
  rw [action_eval,exchange_apply,mul_smul]

theorem fixed_scalar {F : model ρ ρ} (h : F ∈ etaSpace ρ ρ)
    {a : ℂ} (ha : F.val 1 = a • LinearMap.id) : M.exchange F = F := by
  have hg : M.exchange F ∈ etaSpace ρ ρ := by
    intro g
    rw [← map_smul,← show parity g.val • (action ρ ρ g.val (M.exchange F)) =
        action ρ ρ g.val (M.exchange F) by rw [mem_even.mp (H_le g.prop),one_smul],
      ← twist,h g]
  have hs := eta_perm h swap_mem 1
  rw [mul_one] at hs
  exact congrArg Subtype.val (evaluate_inj (show evaluate ρ ρ ⟨_,hg⟩ = evaluate ρ ρ ⟨_,h⟩ by
    apply IntertwiningMap.ext
    change (M.exchange F).val 1 = F.val 1
    rw [exchange_apply,one_mul,hs,ha,map_smul,adj_id]))

theorem eta_fixed [ρ.IsIrreducible] {F : model ρ ρ} (h : F ∈ etaSpace ρ ρ) :
    M.exchange F = F := by
  obtain ⟨a,ha⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2
    (evaluate ρ ρ ⟨F,h⟩)
  rw [IntertwiningMap.algebraMap_apply] at ha
  exact M.fixed_scalar h (a := a) (congrArg IntertwiningMap.toLinearMap ha.symm)

end Metric
end BMSZ.Counting.Paired
