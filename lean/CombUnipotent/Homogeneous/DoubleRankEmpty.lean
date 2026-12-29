import CombUnipotent.Homogeneous.DoubleRankThick

/-! # Empty tables and sources with a strict bound -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

open OrbitFibre

variable [FiniteDimensional ℂ V]
  {X : Type} [AddCommGroup X] [Module (Analysis.SectionTen.Moment.Poly V) X] [Module ℂ X]
  [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly V) X]
  {v : G → X →+ X} {d : Compatible s v}
  {K' : Type*} {ρ : K' → G} {w : K' → X →+ X}

theorem matching_empty (hs : AC.ClassicalCover s) (h : (orbitRanks C ys).points = ∅)
    {x : GroupOf s ys} (hx : x ∈ matchingSector hs ys) : x = 0 := by
  have hle : matchingSector hs ys ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,_,rfl⟩
    exact (Finset.ne_empty_iff_nonempty.mpr ⟨A.base.val,A.base.property⟩ h).elim
  exact hle hx

theorem associatedClass_zero (hs : AC.ClassicalCover s) (hρ : Covers s ρ)
    (hv : Cycle.Valid s ρ ys w) (hz : (orbitRanks C ys).reads X 0) :
    associatedClass hs hρ ys w = 0 := by
  have hp := (Stabilizer.canonical ys hρ).positive hv
  have h := Stabilizer.SquareRoot.reads_unique _ (Stabilizer.canonical_reads hρ hv) hz
  rw [associatedClass,integral_class_zero hp h,map_zero]

theorem strict_both (hs : AC.ClassicalCover s) (hρ : Covers s ρ)
    (hv : Cycle.Valid s ρ ys w) (hz : (orbitRanks C ys).reads X 0)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (D : GroupOf s ys →ₗ[ℂ] Y) :
    D (associatedClass hs hρ ys w) = 0 ∧
    D (associatedClass hs hρ ys (Characters.scale (fun k ↦ Characters.character s 1 1 (ρ k)) w)) =
      0 := by
  simp only [associatedClass_determinant hs hρ hv,associatedClass_zero hs hρ hv hz,map_zero,
    and_self]

end BMSZ.Homogeneous
