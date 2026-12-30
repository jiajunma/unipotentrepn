import CombUnipotent.AC.ReesRankFibre

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    {J : Type} [Fintype J] (M : J → Type)
    [∀ j, AddCommGroup (M j)] [∀ j, Module (Poly V) (M j)]
    [∀ j, Module ℂ (M j)] [∀ j, IsScalarTower ℂ (Poly V) (M j)]
    [∀ j, IsNoetherian (Poly V) (M j)]

/-- Every ideal layer contributes the sum of its component fibre ranks. -/
theorem layer_product_rank (I : Ideal (Poly V)) (x : Module.End ℂ V)
    (h : I ≤ (point x).asIdeal) (n : ℕ) :
    finrank ℂ (Fibre (Layer (∀ j, M j) I n) x) =
      ∑ j, finrank ℂ (Fibre (Layer (M j) I n) x) := by
  letI : ∀ j, Module.Finite (Poly V) (power (M j) I n) :=
    fun j => Module.Finite.of_fg (IsNoetherian.noetherian _)
  letI : ∀ j, Module.Finite ℂ (Fibre (power (M j) I n) x) :=
    fun j => by apply finite_fibre
  calc
    finrank ℂ (Fibre (Layer (∀ j, M j) I n) x) =
        finrank ℂ (Fibre (power (∀ j, M j) I n) x) :=
      fibre_rank (∀ j, M j) h n
    _ = finrank ℂ (∀ j, Fibre (power (M j) I n) x) := by
      obtain ⟨e⟩ := power_fibre_product M I x n
      exact (e.restrictScalars ℂ).finrank_eq
    _ = ∑ j, finrank ℂ (Fibre (power (M j) I n) x) := by
      rw [Module.finrank_pi_fintype ℂ]
    _ = ∑ j, finrank ℂ (Fibre (Layer (M j) I n) x) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (fibre_rank (M j) h n).symm

end BMSZ.AC.Rees
