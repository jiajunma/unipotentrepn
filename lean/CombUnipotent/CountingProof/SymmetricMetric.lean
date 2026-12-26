import CombUnipotent.CountingProof.SymmetricTrace
import CombUnipotent.CountingProof.WeylDiagonal

/-! # Every complex irreducible of the symmetric group is orthogonal -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv LinearMap Representation

variable {I V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ (Perm I) V) [ρ.IsIrreducible]

omit [FiniteDimensional ℂ V] in
theorem Metric.anisotropic {ρ : Representation ℂ (Perm I) V} [ρ.IsIrreducible] (M : Metric ρ) : ∃ x, M.B x x ≠ 0 := by
  have := nontrivial ρ
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  by_contra! h
  apply hx
  apply M.nd.1
  intro y
  have he := h (x+y)
  rw [map_add M.B,LinearMap.add_apply,map_add,map_add,h,h,M.sym y x] at he
  linear_combination (1/2 : ℂ) * he

/-- No choice of real form of a Specht representation is an input. -/
theorem symmetric_metric [Fintype I] : Nonempty (Metric ρ) := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I V with
  | ind n ih =>
    rcases isEmpty_or_nonempty I with hem|hne
    · have := nontrivial ρ
      obtain ⟨v,hv⟩ := exists_ne (0 : V)
      obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one ℂ hv
      have c : Coefficient ρ := ⟨v,d,by rw [hd]; exact one_ne_zero,fun g ↦ by
        rw [show g⁻¹ = g from Subsingleton.elim _ _]⟩
      exact ⟨c.metric⟩
    obtain ⟨a⟩ := hne
    let J := {x : I // x ≠ a}
    let φ : Perm J →* Perm I := Perm.ofSubtype
    have hj : Fintype.card J < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (x := a) (p := fun x ↦ x ≠ a) (not_not.mpr rfl)
    obtain ⟨W,_,_,_,σ,hs,⟨S⟩⟩ := exists_summand φ ρ
    obtain ⟨M⟩ := ih _ hj σ rfl
    obtain ⟨w,hw⟩ := M.anisotropic
    let c : Coefficient ρ := ⟨S.i w,M.B w ∘ₗ S.p,by rw [comp_apply,S.pi]; exact hw,
      S.coefficient_sym (fun g ↦ Reversal.by_stabilizer g a) M w⟩
    exact ⟨c.metric⟩

theorem diagonal_rule [Fintype I] [Nonempty I] :
    ∃ M : Metric ρ,
      IsCompl (M.part 1) (M.part (-1)) ∧
      IsSimpleOrder (Subrepresentation (M.restricted 1).toRepresentation) ∧
      IsSimpleOrder (Subrepresentation (M.restricted (-1)).toRepresentation) ∧
      inducedMultiplicity (V := M.part 1) (intoEven I) eta (M.summand 1) = 1 ∧
      inducedMultiplicity (V := M.part (-1)) (intoEven I) eta (M.summand (-1)) = 0 := by
  obtain ⟨M⟩ := symmetric_metric ρ
  exact ⟨M,M.split,M.irreducible_pair.1,M.irreducible_pair.2,M.eq_8_16⟩

end BMSZ.Counting.Paired
