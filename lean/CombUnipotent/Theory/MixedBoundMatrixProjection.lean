import CombUnipotent.Theory.MixedBoundMatrixVariety

/-! # Dominant projections in the defining matrix coordinates -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {S : ClassicalGroup} {R : Type} [Ring R] [Algebra ℂ R]
  {D : Directions S.G R} (v : Realization S D)
attribute [local instance 2000] LieRing.ofAssociativeRing
variable (I : TwoSidedIdeal R)


def denseProjection {V : Type} [AddCommGroup V] [Module ℂ V]
    (U : Set (End ℂ V)) {k : ℕ} (a : Fin k → Coordinate V) : Prop :=
  ∀ p : MvPolynomial (Fin k) ℂ, (∀ x ∈ U, eval (fun i ↦ a i x) p = 0) → p = 0

def projects {V : Type} [AddCommGroup V] [Module ℂ V]
    (U : Set (End ℂ V)) (k : ℕ) : Prop :=
  ∃ a : Fin k → Coordinate V, denseProjection U a

theorem symbol_project {k : ℕ} (a : Fin k → Coordinate (PBW v).V) :
    Dominant (PBW v) I a ↔ denseProjection (variety v I) (symbol v ∘ a) := by
  unfold Dominant
  rw [support_image]
  simp only [Set.forall_mem_image]
  rfl

theorem matrix_projection (k : ℕ) :
    projects (variety v I) k ↔ ∃ a : Fin k → Coordinate (PBW v).V, Dominant (PBW v) I a := by
  constructor
  · rintro ⟨c,hc⟩
    choose a ha using fun i ↦ symbol_full v (c i)
    refine ⟨a,(symbol_project v I a).mpr ?_⟩
    intro p hp
    apply hc
    intro x hx
    have ht : (fun i ↦ (symbol v ∘ a) i x) = (fun i ↦ c i x) :=
      funext fun i ↦ ha i x hx.1
    rw [← ht]
    exact hp x hx
  rintro ⟨a,h⟩
  exact ⟨_,(symbol_project v I a).mp h⟩

theorem growth_matrix (d : ℕ) :
    Growth I d ↔ ∀ k, projects (variety v I) k → k ≤ d := by
  rw [growth_iff_dimension (PBW v)]
  simp only [matrix_projection,forall_exists_index]

end BMSZ.Theory.MixedBound
