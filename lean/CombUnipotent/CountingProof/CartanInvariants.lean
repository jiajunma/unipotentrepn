import CombUnipotent.CountingProof.CartanStabilizer
import CombUnipotent.CountingProof.CartanBranch

/-! # Multiplicity in induction of the trivial character from the stabilizer -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm
open scoped Classical
variable {I : Type}

namespace Metric

variable [Fintype I] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Perm I) V} (M : Metric ρ)
  {x : Doubled I → ℤ}

def stabilizerMult (hx : ∀ i, x i ≠ 0) (a : ℂ) :=
  inducedMultiplicity (V := M.part a) (toEven hx) 1 (M.summand a)

def fixed (ρ : Representation ℂ (Perm I) V) (x : Doubled I → ℤ) : Submodule ℂ (model ρ ρ) where
  carrier := {F | ∀ g ∈ stabilizer x, action ρ ρ g F = F}
  zero_mem' := fun g _ ↦ map_zero _
  add_mem' {F G} h k g hg := by rw [map_add,h g hg,k g hg]
  smul_mem' c F h g hg := by rw [map_smul,h g hg]

def fixedEquiv (hx : ∀ i, x i ≠ 0) (a : ℂ) :
    characterSpace (V := M.part a) 1 ((M.summand a).comp (toEven hx)) ≃ₗ[ℂ]
      ↥(fixed ρ x ⊓ M.part a : Submodule ℂ (model ρ ρ)) where
  toFun F := ⟨F.val.val,fun g hg ↦ by
    have h : M.summand a (toEven hx ⟨g,hg⟩) F.val = (1:ℂ) • F.val := F.prop ⟨g,hg⟩
    rw [one_smul] at h
    exact congrArg Subtype.val h,F.val.prop⟩
  invFun F := ⟨⟨F.val,F.prop.2⟩,fun g ↦ by
    rw [MonoidHom.one_apply,one_smul]
    exact Subtype.ext (F.prop.1 g.val g.prop)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem stabilizerMult_eq (hx : ∀ i, x i ≠ 0) (a : ℂ) :
    M.stabilizerMult hx a = Module.finrank ℂ
      ↥(fixed ρ x ⊓ M.part a : Submodule ℂ (model ρ ρ)) :=
  (inducedMultiplicity_eq _ _ _).trans (M.fixedEquiv hx a).finrank_eq

end Metric

end BMSZ.Counting.Paired
