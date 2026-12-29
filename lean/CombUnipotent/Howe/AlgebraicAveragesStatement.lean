import CombUnipotent.Howe.AlgebraicDetector

/-!
# Algebraic compact averages and their descending chain criterion

There is no topology on the ambient vector space. Each integral is
taken after application of an arbitrary algebraic linear functional.
-/

noncomputable section
namespace BMSZ.AC.CompactTest

open Module LinearMap MeasureTheory Analysis Analysis.SectionTen.HarishChandra
open Analysis.SectionTen.Moment.Fock QuotientDual StarExact Analysis.OpenCell.Compact

variable {K X : Type} [Group K] [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (dk : Measure K) [IsFiniteMeasure dk]
  [dk.IsInvInvariant] [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
  (r : K →* Module.End ℂ X)

def AlgebraicAverages : Prop :=
  weakContinuous r → (∀ x, FiniteDimensional ℂ (orbit r x)) → FiniteTypes r →
    (∀ κ : K → ℂ, Continuous κ → FiniteKernel κ →
      ∃ S : Submodule ℂ X, FiniteDimensional ℂ S ∧ ∀ x,
        ∃ y ∈ S, y ∈ orbit r x ∧ ∀ l : Dual ℂ X, l y = ∫ k, κ k * l (r k x) ∂dk) ∧
    (∀ (N M : Submodule ℂ X) (Y : Type) [AddCommGroup Y] [Module ℂ Y]
      (F : Factor N M Y) (h : ∀ k, Respects N M (r k)), FiniteTypes (F.induced r h)) ∧
    ∀ C : Set (Submodule ℂ X), (∀ U : C, ∀ k x, x ∈ U.val → r k x ∈ U.val) →
      ∀ κ : K → ℂ, Continuous κ → FiniteKernel κ →
      (∀ N M : C, N < M → ∃ x ∈ M.val, ∃ l : Dual ℂ X,
        (∀ y ∈ N.val, l y = 0) ∧ (∫ k, κ k * l (r k x) ∂dk) ≠ 0) →
      WellFounded ((· < ·) : C → _ → Prop)

theorem algebraic_averages : AlgebraicAverages dk r := by
  intro hr ho hf
  exact ⟨fun _ hκ ht ↦ finite_orbit_averages (dk := dk) hr ho hf hκ ht,
    fun _ _ _ _ _ F h ↦ F.finite_tests hr ho hf h dk,
    fun C hC _ hκ ht hd ↦ dcc_of_detection C
      (algebraic_detection (dk := dk) C hr ho hf hC hκ ht hd)⟩

end BMSZ.AC.CompactTest
