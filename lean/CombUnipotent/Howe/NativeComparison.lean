import CombUnipotent.Howe.NativeMotion
import CombUnipotent.Howe.ClassicalPhases
import CombUnipotent.Howe.Corrections
import CombUnipotent.Howe.SchwartzGrades
import CombUnipotent.Analysis.NativePolynomialModel

/-!
# The joint model of the two compact actions and opposite derivatives

One family of linear equivalences gives both comparisons. For either
member a raising multiplier is the opposite derived operator minus
a finite sum of lower equivariant maps.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open BMSZ.Analysis.SectionTen.Moment Fock Fock.Schrodinger
open BMSZ.ClassicalSpace BMSZ.Howe Module Symplectic Heisenberg
open Theory.GoodIntegral.OscillatorChoice.Rallis.Ladder

attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

theorem grade_model :
    ∃ Y : ∀ d, (S.space.phases A.space P.model.howe).Grade d ≃ₗ[ℂ] grade P.dim d,
      (S.space.phases_post A.space P.model.howe).Models P.gradeSource Y ∧
      (S.space.phases_pre A.space P.model.howe).Models P.gradeTarget Y ∧
      (S.space.phases_post A.space P.model.howe).Corrects Y P.targetOperators ∧
      (S.space.phases_pre A.space P.model.howe).Corrects Y P.sourceOperators := by
  obtain ⟨ι, _, α, β, R, φ, C, ho, hi, _, h1, hφ⟩ := P.polynomial_model
  obtain ⟨c⟩ := Coordinates.of_range (P := S.space.phases A.space P.model.howe)
    C.injective fun x ↦ by rw [ho]; exact (S.space.phases_neg_eq A.space P.model.howe x).symm
  have he : ∀ d, (Slot ι d).map φ = grade P.dim d := slot_image h1 hφ C
  obtain ⟨a⟩ := P.source_motion C ho hi h1 hφ
  obtain ⟨b⟩ := P.target_motion C ho hi h1 hφ
  have := separating (X := Model P.dim)
  refine ⟨c.realization hi he, a.models c _ _ hi he, b.models c _ _ hi he,
    c.corrects hi he _ a ?_, c.corrects hi he _ b ?_⟩
  · intro q hq
    obtain ⟨u, hu⟩ := leading_target C R ho hq
    obtain ⟨t⟩ := (P.native_axes C R ho).2
    refine ⟨_, t.diff.act u, hu, preserves_act (σ := P.targetOperators) t.diff u, ?_, ?_⟩
    · intro p
      rw [t.act, Chart.onTarget, Fock.Oscillator.realize_derived hφ]
      rfl
    intro k x
    exact t.diff.intertwines_act (P.compactSource k)
      (fun g z ↦ (Symplectic.commutes P.ω g k.val z).symm) t.diff u x
  intro q hq
  obtain ⟨u, hu⟩ := leading_source C R ho hq
  obtain ⟨t⟩ := (P.native_axes C R ho).1
  refine ⟨_, t.diff.act u, hu, preserves_act (σ := P.sourceOperators) t.diff u, ?_, ?_⟩
  · intro p
    rw [t.act, Chart.onSource, Fock.Oscillator.realize_derived hφ]
    rfl
  intro k x
  exact t.diff.intertwines_act (P.compactTarget k)
    (fun g z ↦ Symplectic.commutes P.ω k.val g z) t.diff u x

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
