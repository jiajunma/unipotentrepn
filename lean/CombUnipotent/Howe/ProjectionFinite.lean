import CombUnipotent.Howe.ProjectionTerminal
import CombUnipotent.Analysis.IntegralCycleFamilyParabolicGraded
import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionNoetherian

/-!
# Finiteness of graded modules supported at a single point

A high enough power of the point ideal acts trivially. The successive
layers are the ordinary fibres of the powers at the same point.
The polynomial algebra has an infinite set of formal coordinates,
so Noetherianity here is that of the module.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Module OrbitFibre

variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  [Module (Poly V) E] [IsScalarTower ℂ (Poly V) E] [IsNoetherian (Poly V) E]

set_option maxHeartbeats 450000 in
theorem finite_of_point_power (x : Module.End ℂ V) {n : ℕ}
    (kill : power E (Moment.point x).asIdeal n = ⊥) : FiniteDimensional ℂ E := by
  let I := (Moment.point x).asIdeal
  have h : ∀ k l : ℕ, k+l = n → FiniteDimensional ℂ (power E I k) := by
    intro k l
    induction l generalizing k with
    | zero =>
      intro e
      rw [Nat.add_zero] at e
      subst k
      rw [show power E I n = ⊥ from kill]
      infer_instance
    | succ l ih =>
      intro e
      have := ih (k+1) (by omega)
      have : Module.Finite (Poly V) (power E I k) := inferInstance
      have := finite_fibre (power E I k) x
      let i := Submodule.inclusion (power_le E I k)
      let q := (multiple (power E I k) I).mkQ
      refine Module.Finite.of_exact (f := i.restrictScalars ℂ)
        (g := q.restrictScalars ℂ) ?_ (Submodule.mkQ_surjective (multiple (power E I k) I))
      intro z
      change q z = 0 ↔ ∃ y, i y = z
      rw [show q z = 0 ↔ z ∈ multiple (power E I k) I from
        Submodule.Quotient.mk_eq_zero _, multiple_mem]
      exact ⟨fun hz ↦ ⟨⟨z.val,hz⟩,rfl⟩,fun ⟨y,hy⟩ ↦ by rw [← hy]; exact y.prop⟩
  have he := h 0 n (zero_add n)
  rw [power_zero] at he
  exact Module.Finite.equiv ((Submodule.topEquiv (R := Poly V) (M := E)).restrictScalars ℂ)

theorem finite_of_origin {A : ClassicalGroup} {d : A.CoverData} {X : Type}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] {π : A.G →* (X →L[ℂ] X)}
    {F : Layers A.V X} (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype π F)
    (h : ∀ x, Moment.point x ∈ Module.support (Poly A.V) F.Gr → x = 0) :
    FiniteDimensional ℂ F.Gr := by
  have := Polarized.graded_noetherian f
  have hs := FamilyBounds.Weak.support_of_matrices (d := d) f
    (Moment.point (0 : Module.End ℂ A.V)).asIdeal fun x hx r hr ↦ by
      rw [h x hx]
      exact RingHom.mem_ker.mp hr
  obtain ⟨_,hn⟩ := FamilyBounds.Weak.nilpotent_of_support hs
  exact finite_of_point_power _ hn

end BMSZ.Theory.Paper.Howe
