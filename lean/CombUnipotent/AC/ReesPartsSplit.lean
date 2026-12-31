import CombUnipotent.AC.ReesPartsSpace

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.Analysis BMSZ.Analysis.SectionTen
open StarExact QuotientDual InductionStep ClassicalGroup.RallisRange
open Moment Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  (π : A.G →* (E →L[ℂ] E))

include d

/-- The two coordinate inclusions add to a topological isomorphism. -/
theorem central_sum_equiv : ∃ e : (∀ b : Bool, ↥(centralPart π b)) ≃L[ℂ] E, ∀ x, e x = (x false).val + (x true).val := by
  refine ⟨{
    toFun := fun x => (x false).val + (x true).val
    invFun := fun x b => match b with
      | false => ⟨x - Deck.projection π x, by
          change Deck.projection π (x - Deck.projection π x) = 0
          rw [map_sub, Deck.twice d π, sub_self]⟩
      | true => ⟨Deck.projection π x, ⟨x, rfl⟩⟩
    left_inv := by
      intro x
      funext b
      cases b with
      | false =>
        apply Subtype.ext
        have hker : Deck.projection π (x false).val = 0 := (x false).property
        have hran : Deck.projection π (x true).val = (x true).val :=
          (Deck.mem d π).mp (x true).property
        show (x false).val + (x true).val -
          Deck.projection π ((x false).val + (x true).val) = (x false).val
        rw [map_add, hker, zero_add, hran]
        simp
      | true =>
        apply Subtype.ext
        have hker : Deck.projection π (x false).val = 0 := (x false).property
        have hran : Deck.projection π (x true).val = (x true).val :=
          (Deck.mem d π).mp (x true).property
        show Deck.projection π ((x false).val + (x true).val) = (x true).val
        rw [map_add, hker, zero_add, hran]
    right_inv := by
      intro x
      show x - Deck.projection π x + Deck.projection π x = x
      simp
    map_add' := by
      intro x y
      show (x false).val + (y false).val + ((x true).val + (y true).val) =
        ((x false).val + (x true).val) + ((y false).val + (y true).val)
      exact add_add_add_comm _ _ _ _
    map_smul' := by
      intro r x
      change r • (x false).val + r • (x true).val =
        r • ((x false).val + (x true).val)
      exact (smul_add _ _ _).symm
    continuous_toFun := (continuous_apply false).subtype_val.add (continuous_apply true).subtype_val
    continuous_invFun := by
      apply continuous_pi
      intro b
      cases b with
      | false =>
          apply continuous_induced_rng.mpr
          change Continuous fun x : E => x - Deck.projection π x
          exact continuous_id.sub (Deck.projection π).continuous
      | true =>
          apply continuous_induced_rng.mpr
          change Continuous fun x : E => Deck.projection π x
          exact (Deck.projection π).continuous
  }, by intro x; rfl⟩

end BMSZ.Theory.LeviExtension
