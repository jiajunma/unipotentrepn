import CombUnipotent.AC.ReesFiniteLevels
import CombUnipotent.AC.ReesBoundNext
import CombUnipotent.AC.Source

/-! # Goodness from the finite graded module in the given Harish-Chandra model
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular

variable {V X G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [Group G] {Q : ClassicalSpace V} {s : Cover G Q} [FiniteDimensional ℂ V]
    (M : HC s X) (F : Layers V X) (ha : ∀ a, F.act a = M.D (HC.direction Q a))

include ha in
theorem finite_next (n : ℕ) (hf : FiniteDimensional ℂ (F.space n)) :
    FiniteDimensional ℂ (F.nextSpace n) := by
  have := M.grow_finite (F.space n)
  exact Submodule.finiteDimensional_of_le (S₂ := M.grow (F.space n))
    (next_bounded F M.D (HC.direction Q) ha n)

include ha in
theorem good_of_symbol (hf : Module.Finite (Poly V) F.Gr)
    (he : ∀ x, ∃ n, x ∈ F.space n)
    (hk : ∀ g n x, x ∈ F.space n → M.K g x ∈ F.space n) :
    Good F M.K := by
  have h := finite_levels F hf (finite_next M F ha)
  exact ⟨h,he,hk,(F.finite_iff_recurrence h).mp hf⟩

end BMSZ.AC.Rees
