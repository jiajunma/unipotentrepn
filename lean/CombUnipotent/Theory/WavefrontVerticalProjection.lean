import CombUnipotent.Theory.WavefrontVerticalStrict
import CombUnipotent.Theory.WavefrontVerticalHaar

/-! # Uniform separation of the radical from the real Levi block -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

theorem vertical_projection :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Chart V, Block hp x → ∀ v : Vertical C P,
      ‖chart v.R‖ ≤ D * ‖act x v‖ := by
  obtain ⟨A,hA,ha⟩ := conjugation_comparison C P
  refine ⟨‖offDiagonal hp‖ * A,mul_nonneg (norm_nonneg _) hA,fun x hx v ↦ ?_⟩
  have hb := (offDiagonal hp).le_opNorm (x + chart v.R)
  rw [offDiagonal_block hp hx v] at hb
  rw [mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left (ha x v) (norm_nonneg _))

theorem coordinates_projection {L : Type} (a : L → Chart V)
    (hs : ∀ l (t : ℝ), Block hp (t • a l)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ l (v : Vertical C P), ‖chart v.R‖ ≤ D * ‖act (a l) v‖ := by
  obtain ⟨D,hD,h⟩ := vertical_projection hp
  exact ⟨D,hD,fun l ↦ h _ (by simpa only [one_smul] using hs l 1)⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
