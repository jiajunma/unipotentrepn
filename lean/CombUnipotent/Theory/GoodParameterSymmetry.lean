import CombUnipotent.Theory.GoodParameterParity

/-! # The group of automorphisms respecting the invariant center -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

variable {R Z : Type} [Ring R] [Algebra ℂ R] (F : Central.Extension R Z)

/-- The group preserving the fixed coordinates and acting by sign on
the Pfaffian. It contains every admissible adjoint action. -/
def symmetry : Subgroup (R ≃ₐ[ℂ] R) where
  carrier := {σ | F.Allowed σ}
  one_mem' := ⟨fun _ ↦ rfl,.inl rfl⟩
  mul_mem' {σ τ} h k := by
    refine ⟨fun z ↦ ?_,?_⟩
    · change σ (τ _) = _
      rw [k.1,h.1]
    · change σ (τ _) = _ ∨ σ (τ _) = _
      rcases h.2 with h|h <;> rcases k.2 with k|k <;> simp [k,h]
  inv_mem' {σ} h := by
    refine ⟨fun z ↦ ?_,?_⟩
    · apply σ.injective
      exact (σ.apply_symm_apply _).trans (h.1 z).symm
    · rcases h.2 with e|e
      · left
        apply σ.injective
        exact (σ.apply_symm_apply _).trans e.symm
      · right
        apply σ.injective
        exact (σ.apply_symm_apply _).trans (by rw [map_neg,e,neg_neg])

def action : F.Action (symmetry F) where
  act := (symmetry F).subtype
  allowed σ := σ.property
  exchange := ⟨⟨F.swap,F.fixed,Or.inr F.negative⟩,rfl⟩

/-- The auxiliary symmetry group selects exactly the same stable ideal
as any admitted complex adjoint action, for singular or regular points. -/
theorem independent {H : Type} [Group H] (A : F.Action H) (d : TypeAPacket.Duflo R)
    (χ : TypeAPacket.Character R) (I : TwoSidedIdeal R) :
    Maximal ((action F).Admissible χ) I ↔ Maximal (A.Admissible χ) I :=
  ((action F).maximal_iff d χ I).trans (A.maximal_iff d χ I).symm

end BMSZ.Theory.GoodParameter
