import CombUnipotent.AC.ReesObstructionHit
import CombUnipotent.AC.ReesFinitePreimage
import CombUnipotent.AC.ReesObstructionScalar
import CombUnipotent.AC.ReesFiniteSpecialization

/-! # Finiteness of coefficients follows from the graded module
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    (F : Layers V X) (hf : Module.Finite (Poly V) F.Gr)

include hf in
theorem obstruction_finite (n : ℕ) : FiniteDimensional ℂ (F.obstruction n).range := by
  obtain ⟨U,hU,hu⟩ := finite_specializations (F.obstruction n) (obstruction_scalars F n)
    ⊤ hf.fg_top
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  rintro _ ⟨x,rfl⟩
  exact hu x Submodule.mem_top

include hf in
theorem finite_levels
    (hb : ∀ n, FiniteDimensional ℂ (F.space n) → FiniteDimensional ℂ (F.nextSpace n))
    (n : ℕ) : FiniteDimensional ℂ (F.space n) := by
  induction n with
  | zero => rw [F.start]; infer_instance
  | succ n ih =>
    have := hb n ih
    have := obstruction_finite F hf n
    have := controlled_preimage (F.nextSpace n) (F.obstruction n).range
    apply Submodule.finiteDimensional_of_le
      (S₂ := (F.obstruction n).range.comap (F.nextSpace n).mkQ)
    exact fun _ hx ↦ obstruction_hit F n hx

end BMSZ.AC.Rees
