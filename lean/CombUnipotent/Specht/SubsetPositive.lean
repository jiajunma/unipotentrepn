import CombUnipotent.Specht.SubsetBound

/-! # Lower bounds from a nonzero map for the stabilizer -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Representation
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (i : Fin a ↪ Fin n) (σ : Representation ℂ (Perm (Fin a)) V)
  (ρ : Representation ℂ (Perm (Fin n)) W)
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

def HasRowMap : Prop :=
  ∃ F : W →ₗ[ℂ] V, F ≠ 0 ∧ ∀ (g : Perm (Fin n)) (h : Perm (Fin a)),
    (∀ k, g (i k) = i (h k)) → ∀ x, F (ρ g x) = σ h (F x)

theorem row_space_pos (h : HasRowMap i σ ρ) :
    0 < Module.finrank ℂ (rowSpace i σ ρ) := by
  obtain ⟨F,hF,hf⟩ := h
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨F,hf⟩,fun e ↦ hF (congrArg Subtype.val e)⟩

theorem fixed_space_pos (h : HasRowMap i σ ρ) :
    0 < Module.finrank ℂ (Representation.IntertwiningMap (ρ.comp (Perm.viaEmbeddingHom i)) σ) := by
  obtain ⟨F,hF,hf⟩ := h
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨F,fun g ↦ LinearMap.ext (hf _ g (Perm.viaEmbedding_apply g i))⟩,?_⟩
  exact fun he ↦ hF (congrArg IntertwiningMap.toLinearMap he)

end BMSZ.Counting.Pieri
