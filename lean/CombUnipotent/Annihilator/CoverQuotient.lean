import CombUnipotent.Annihilator.Quotients

/-! # The quotient at a cover of stable submodules
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {R V : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]

theorem cover_factor {U T : Submodule R V} (h : U ⋖ T) :
  ∃ M : Fibre R, M.Simple ∧ Nonempty (Factor (differentiated R V) M (U.restrictScalars ℂ) (T.restrictScalars ℂ)) := by
  let N := U.comap T.subtype
  letI : IsSimpleModule R (T ⧸ N) :=
    (covBy_iff_quot_is_simple h.le).mp h
  refine ⟨differentiated R (T ⧸ N), ?_, ?_⟩
  · exact simple_differentiated R (T ⧸ N)
  · refine ⟨⟨fun a x ↦ T.smul_mem a x.property,
      N.mkQ.restrictScalars ℂ, N.mkQ_surjective, ?_, ?_⟩⟩
    · intro v
      change (Submodule.Quotient.mk v : T ⧸ N) = 0 ↔ v ∈ N
      exact Submodule.Quotient.mk_eq_zero N
    · intro a v
      exact N.mkQ.map_smul a v

end BMSZ.Counting.Continuation.AV.Composition
