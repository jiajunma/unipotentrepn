import CombUnipotent.Howe.CenterZero
import CombUnipotent.Howe.ProjectionDiagram

/-!
# The full scalar center and its two projections in dimension at most one

In this range the velocity algebra is the scalar algebra. Every
algebra automorphism is allowed in the full-group fixed point test.
Both triangular projections are the augmentation.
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

open GoodOscillator Module
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
  {D : Directions S.G B} (v : Realization S D)
  (hd : S.sig.dim ≤ 1)

def constants (s : Signature) (B : Type) [Ring B] [Algebra ℂ B] : Center s ℂ B where
  incl := algebraMap ℂ B
  value c _ := c
  separates := fun _ _ h ↦ congrArg _ (h (List.replicate _ 0) List.length_replicate)

include hd in
theorem tiny_tangent : v.tangent = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨X,rfl⟩
  simp [Realization.element,tiny_lie hd v.cover X]

def trivial_triangle (hd : S.sig.dim ≤ 1) : Triangle v.tangent (S.sig.dim/2) where
  upper := ⊥
  lower := ⊥
  torus := ⊥
  pos := bot_le
  neg := bot_le
  diag := bot_le
  decompose z hz := by
    rw [tiny_tangent v hd,Submodule.mem_bot] at hz
    exact ⟨0,0,0,by simp [hz]⟩
  coordinates := 0
  rho := 0

def tiny_harish (hd : S.sig.dim ≤ 1) : v.HarishChandra (constants S.sig B) where
  extra := Set.univ
  preserves σ _ x hx := by
    rw [tiny_tangent v hd,Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  identifies x := by
    obtain ⟨c,rfl⟩ := tiny_envelope v hd x
    rw [← Algebra.algebraMap_eq_smul_one]
    exact iff_of_true (Set.mem_range_self c)
      ⟨Algebra.commutes c,fun σ _ ↦ σ.commutes c⟩
  roots := trivial_triangle v hd
  evaluations l _ := by
    let a := (GoodOscillator.extend (0 : realLie v.cover →ₗ⁅ℝ⁆ ℂ)).comp v.iso.toAlgHom
    let f := a.toLinearMap
    have hz : ∀ x : (⊥ : Submodule ℂ B), x.val = 0 := fun x ↦ x.prop
    have he : ∀ z, f ((constants S.sig B).incl z) = z := fun z ↦ a.commutes z
    refine ⟨⟨f,f,map_one a,map_one a,?_,?_,?_,?_,?_,?_⟩,he,he⟩
    all_goals
      intro p x
      have z : p = 0 := Subtype.ext (hz p)
      rw [z]
      simp [Triangle.weight]

theorem initial_harish (p : Paint []) :
    Nonempty ((GoodOscillator.standard (atCover p)).HarishChandra (diagramStage p rfl).center) :=
  ⟨tiny_harish _ (by rw [empty_dimension];split <;> decide)⟩

end BMSZ.Theory.Paper.Howe
