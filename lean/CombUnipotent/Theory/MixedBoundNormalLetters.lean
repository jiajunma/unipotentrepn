import CombUnipotent.Theory.MixedBoundProjectedRadical

/-! # Finite coordinates for every linear symbol -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) {r : ℕ}
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds.Weak
variable (b : Basis (Fin r) ℂ (Module.End ℂ B.V))


theorem letter (a : Coordinate B.V) :
    ∃ p : MvPolynomial (Fin r) ℂ, p.totalDegree ≤ 1 ∧
      observed B I (X a) = on_coordinates B I b.coord p := by
  refine ⟨expansion b (X a),?_,(expanded_variable B I b a).symm⟩
  rw [expansion,aeval_X]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  rw [← smul_eq_C_mul]
  exact (totalDegree_smul_le _ _).trans (totalDegree_X i).le

theorem constant_symbol (c : ℂ) :
    principal B I 0 (c • (⟨1,(identity_term B).prop⟩ : (B.V ^ 0 : Submodule ℂ R))) = on_coordinates B I b.coord (C c) := by
  change principal B I 0 (c • (⟨1,(identity_term B).prop⟩ : (B.V ^ 0 : Submodule ℂ R))) =
    observed B I (rename b.coord (C c))
  rw [map_smul,rename_C,← mul_one (C c),← smul_eq_C_mul,map_smul]
  exact congrArg (c • ·) (congrArg ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ
    (one_smul (Poly B.V) (identity_symbol B)).symm)

theorem product_symbol (a : Coordinate B.V) (n : ℕ)
    (z : R) (hz : z ∈ B.V ^ n) :
    principal B I (n+1) ⟨_,(filtration B).step a (n+1) z hz⟩ =
      operate B I (X a) (principal B I n ⟨z,hz⟩) :=
  congrArg ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ
    ((filtration B).term_act (n+1) ⟨z,hz⟩ a)

theorem replace_product (a : Coordinate B.V) (p : MvPolynomial (Fin r) ℂ) :
    ∃ q : MvPolynomial (Fin r) ℂ, q.totalDegree ≤ p.totalDegree + 1 ∧
      operate B I (X a) (on_coordinates B I b.coord p) = on_coordinates B I b.coord q := by
  obtain ⟨t,ht,he⟩ := letter B I b a
  refine ⟨p*t,(totalDegree_mul p t).trans (Nat.add_le_add_left ht _),?_⟩
  change operate B I (X a) (observed B I (rename b.coord p)) =
    observed B I (rename b.coord (p*t))
  rw [← observed_mul,mul_comm,observed_mul,he,map_mul,observed_mul]
  rfl

end BMSZ.Theory.MixedBound
