import CombUnipotent.JInduction.Definition

/-! # The first occurrence on a direct product of reflection subgroups -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

variable {G H : Type} [Group G] [Group H]
  {U V W X : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [Finite G] [Finite H] {a c : ℕ}

theorem product_simple (A : Representation ℂ G U) (B : Representation ℂ H V)
    (ha : A.IsIrreducible) (hb : B.IsIrreducible) : (product A B).IsIrreducible := by
  apply simple_of_end
  exact (outer_hom A B A B).trans (by rw [IsIrreducible.finrank_intertwiningMap_self,
    IsIrreducible.finrank_intertwiningMap_self, one_mul])

theorem product_occurrence (φ : G →* SignedPerm I) (ψ : H →* SignedPerm J)
    (A : Representation ℂ G U) (B : Representation ℂ H V) (d : ℕ) :
    occurrence (join φ ψ) (product A B) d =
      ∑ r : Fin (d+1), occurrence φ A r.val * occurrence ψ B (d-r.val) := by
  apply Nat.cast_injective (R := ℂ)
  simp only [occurrence_avg, product_char, Prod.fst_inv, Prod.snd_inv, Nat.cast_sum, Nat.cast_mul]
  exact poly_average φ ψ (fun g ↦ A.character g⁻¹) (fun h ↦ B.character h⁻¹) d

theorem First.product_first {φ : G →* SignedPerm I} {ψ : H →* SignedPerm J}
    {A : Representation ℂ G U} {B : Representation ℂ H V}
    (ha : First (occurrence φ A) a) (hb : First (occurrence ψ B) c) :
    First (occurrence (join φ ψ) (product A B)) (a+c) :=
  fun d hd ↦ (product_occurrence φ ψ A B d).trans (ha.convolve hb d hd)

theorem occurrence_rename (e : I ≃ K) (φ : G →* SignedPerm I) (A : Representation ℂ G U)
    (d : ℕ) : occurrence ((rename e).comp φ) A d = occurrence φ A d := by
  apply Nat.cast_injective (R := ℂ)
  simp only [occurrence_avg, MonoidHom.comp_apply, renamed_poly]

omit [Fintype I] [Fintype J] [Finite G] [Finite H] in
theorem join_inj {φ : G →* SignedPerm I} {ψ : H →* SignedPerm J}
    (hf : Function.Injective φ) (hg : Function.Injective ψ) : Function.Injective (join φ ψ) := by
  intro x y he
  have h : (φ x.1,ψ x.2) = (φ y.1,ψ y.2) := Roots.blocks_injective he
  exact Prod.ext (hf (Prod.mk.inj h).1) (hg (Prod.mk.inj h).2)

omit [Fintype I] [Fintype J] in
theorem product_over {A : Representation ℂ G U} {B : Representation ℂ H V}
    {M : Representation ℂ (SignedPerm I) W} {N : Representation ℂ (SignedPerm J) X}
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ X]
    {φ : G →* SignedPerm I} {ψ : H →* SignedPerm J}
    (ha : 0 < finrank ℂ (A.IntertwiningMap (M.comp φ)))
    (hb : 0 < finrank ℂ (B.IntertwiningMap (N.comp ψ))) :
    0 < finrank ℂ ((product A B).IntertwiningMap ((product M N).comp (φ.prodMap ψ))) := by
  exact (Nat.mul_pos ha hb).trans_eq (outer_hom A B (M.comp φ) (N.comp ψ)).symm

end BMSZ.Counting.JInduction
