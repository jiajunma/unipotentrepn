import CombUnipotent.Annihilator.ProjectionDimension

/-! # Existence of the dimension on any finite dimensional complex dual -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.DualSpace
open Module MvPolynomial
open scoped Classical

variable {E : Type} [AddCommGroup E] [Module ℂ E] {S T : Set (Dual ℂ E)} {d k : ℕ}

theorem Dense.independent {a : Fin k → E} (h : Dense S a) : LinearIndependent ℂ a := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have e : (∑ j, C (c j) * X j : MvPolynomial (Fin k) ℂ) = 0 := by
    apply h
    intro ξ _
    simpa only [map_sum,map_mul,eval_C,eval_X,Function.comp_apply,map_smul,smul_eq_mul,
      map_zero] using congrArg ξ hc
  have hi := congrArg (eval (Pi.single i (1 : ℂ))) e
  simpa [Pi.single_apply] using hi

variable [FiniteDimensional ℂ E]

theorem finite (S : Set (Dual ℂ E)) : ∃ d, AtMost S d := by
  refine ⟨finrank ℂ E,fun k a ha ↦ ?_⟩
  simpa only [Fintype.card_fin] using ha.independent.fintype_card_le_finrank

/-- The zero and empty sets both have value zero. All applications to orbit
closures and to supports of nonzero modules are in the nonempty case. -/
def dim (S : Set (Dual ℂ E)) := Nat.find (finite S)

theorem dim_spec (S : Set (Dual ℂ E)) : Dimension S (dim S) :=
  ⟨Nat.find_spec _,fun ⟨_,hl,h⟩ ↦ Nat.find_min (finite S) hl h⟩

theorem dim_le : dim S ≤ k ↔ AtMost S k :=
  ⟨fun h n a ha ↦ ((dim_spec S).1 n a ha).trans h,(dim_spec S).le⟩

theorem dim_mono (h : S ⊆ T) : dim S ≤ dim T :=
  (dim_spec S).mono (dim_spec T) h

end BMSZ.Counting.Continuation.AV.DualSpace
