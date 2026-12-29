import CombUnipotent.Analysis.NativeRallisCoordinates
import CombUnipotent.Analysis.NativeDescent

/-!
# The test in corrected JAMS Lemma 7.10 on the matrix source

The displayed coordinates give the real Schwartz chart. The operator in this
chart is pullback and the same positive Schwartz function works for every
element. The measure on the source is the pushforward from the original cover.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
open Theory Theory.GoodIntegral Theory.SiegelSeed Orbit Module
open Symplectic Symplectic.Two Heisenberg ClassicalSpace CompactFrame
open OscillatorChoice.Rallis OscillatorChoice.Rallis.Orbital
open scoped SchwartzMap

variable {S A U R : ClassicalGroup} {l m n k κ : ℕ}
  (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)
  (h : Appears S.sig A.sig U.sig k κ)

private theorem inverse_rep (S : ClassicalGroup) (g : S.linearPart.G) :
    rep S (S.matrixLift g)⁻¹ = rep S.linearPart g⁻¹ := by
  rw [map_inv,map_inv]
  exact congrArg Inv.inv ((S.linear_rep (S.matrixLift g)).symm.trans
    (congrArg (rep S.linearPart) (S.proj_matrixLift g)))

include h in
/-- The same chart both realizes the operator and counts the independent vectors. -/
theorem scalar_test_chart :
    ∃ (T : Model n ≃L[ℂ] Model n)
      (t : S.linearPart.G → Analysis.Coord n ≃L[ℝ] Analysis.Coord n),
      (∀ g v x, T (Symplectic.source (d.linearOscillator p) g (T.symm v)) x = v (t g x)) ∧
      T (SiegelVacuum.vector n) = SiegelVacuum.vector n ∧
      (quaternionic S.sig.kind = false →
        ∃ f : Analysis.Coord n ≃ₗ[ℝ] (Fin R.sig.p → Fixed.space S.space),
          ∀ g x i, (f (t g x) i).val = (rep S.linearPart g⁻¹).val (f x i)) ∧
      (quaternionic S.sig.kind →
        R.sig.p = k ∧ R.sig.p = 2 * (R.sig.p / 2) ∧
        ∃ f : Analysis.Coord n ≃ₗ[ℝ] (Fin (R.sig.p / 2) → S.V),
          ∀ g x i, f (t g x) i = (rep S.linearPart g⁻¹).val (f x i)) := by
  obtain ⟨D⟩ := d.rallis_plane h
  obtain ⟨c,a⟩ := SiegelDistribution.aligned D d.D₀.howe d.D₀.basis
  refine ⟨(SiegelDistribution.turnModel c).op,fun g ↦ Orbital.matrix a (S.matrixLift g),
    fun g v x ↦ pullback a h (OscillatorChoice.phases p) (S.matrixLift g) v x,?_,?_,?_⟩
  · rw [SiegelVacuum.vector_eq]
    exact action_fixed c
  · intro hq
    obtain ⟨f,hf⟩ := real_test a hq
    exact ⟨f,fun g x i ↦ by rw [hf,inverse_rep]⟩
  intro hq
  obtain ⟨hp,he⟩ := d.quaternionic_columns h hq
  obtain ⟨f,hf⟩ := quaternionic_test a h hq
  exact ⟨hp,he,f,fun g x i ↦ by rw [hf,inverse_rep]⟩

include h in
theorem scalar_test_positive (g : S.linearPart.G) :
    ∃ r : ℝ, 0 < r ∧ (d.linearOscillator p).coeff (1,g)
      (SiegelVacuum.vector n) (SiegelVacuum.vector n) = r := by
  obtain ⟨u,rfl⟩ := S.native.cover.onto g
  rw [d.linear_coeff p]
  obtain ⟨r,hr,he⟩ := SiegelVacuum.positive d h (OscillatorChoice.phases p) u
  rw [SiegelVacuum.overlap_eq] at he
  rw [SiegelVacuum.vector_eq]
  exact ⟨r,hr,he⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
