import CombUnipotent.Theory.JAMSFlagPresentation
import CombUnipotent.Theory.JAMSProjected

/-! # The exact Verma shift on the standard flag of the full endomorphism algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

theorem linear_shift {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B :
    Basis (Fin n) ℂ V) {l : List ℤ} (hl : l.length = n) (x : Family.linear.Lie n) (h : asEnd B x ∈
    triangular B (Equiv.refl _)) :
    (flagWeight B l - (roots B (Equiv.refl _)).rho) (projection B (Equiv.refl _) ⟨asEnd B x, h⟩)
      = Family.weight l x := by
  let d : diagonalLie B := projection B (Equiv.refl _) ⟨asEnd B x, h⟩
  change halfWeight B (Equiv.refl _) (listEntry l) d -
    (roots B (Equiv.refl _)).rho d = Family.weight l x
  rw [linear_half_sum B l d, linear_rho_sum B d, positive_sum_twiceRho B d,
    linear_weight_sum hl x]
  have he : ∀ i, coordinate B i d = x.val i i := fun i =>
    linear_projected_coord B x h i
  simp only [he]

theorem flag_relations {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B
    : Basis (Fin n) ℂ V) (l : List ℤ) :
    (roots B (Equiv.refl _)).relations (flagWeight B l) = Submodule.span (endData V).U
      (Set.range (flagGenerator B l)) := by
  rfl

theorem linear_model_gen {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V)
    (x : Family.linear.Lie n) :
    linearModel B (ι ℂ x) = ι ℂ (asEnd B x) := by
  exact extendLie_gen (endEquiv B) x

theorem borel_preimage {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B
    : Basis (Fin n) ℂ V) (y : triangular B (Equiv.refl _)) :
    ∃ x : Family.linear.Lie n, (∀ i j, j < i → x.val i j = 0) ∧ asEnd B x = y.val := by
  obtain ⟨x, hx⟩ := (endEquiv B).surjective y.val
  change asEnd B x = y.val at hx
  refine ⟨x, ?_, hx⟩
  exact (end_triangular B x).mp (by rw [hx]; exact y.property)

end BMSZ.Theory.Paper.JAMS.Family
