import CombUnipotent.Theory.MixedBoundOrbitRanks

/-! # Finitely many full orbits in a nilpotent saturation -/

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

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
   {C : ClassicalSpace V} {x y : End ℂ V}


def fullSet (C : ClassicalSpace V) (x : End ℂ V) := {y | FullOrbit C x y}

def complexSaturation (C : ClassicalSpace V) (U : Set (End ℂ V)) :=
  {y | ∃ x ∈ U, FullOrbit C x y}

omit [FiniteDimensional ℂ V] in
theorem full_trans (h : FullOrbit C x y) {z : End ℂ V} (k : FullOrbit C y z) :
    FullOrbit C x z := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hg'⟩ := k
  refine ⟨g*f,C.isometryGroup.mul_mem hg hf,fun v ↦ ?_⟩
  change z (g (f v)) = g (f (x v))
  rw [hg',he]

theorem finite_saturation (U : Set (End ℂ V))
    (h : U ⊆ C.g) (hn : ∀ x ∈ U, IsNilpotent x) :
    ∃ T : Set (End ℂ V), T.Finite ∧ T ⊆ U ∧ complexSaturation C U ⊆ ⋃ x ∈ T, fullSet C x := by
  let W := profile '' U
  choose f hf he using fun i : W ↦ (show ∃ x ∈ U, profile x = i.val from i.prop)
  refine ⟨Set.range f,Set.finite_range f,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hf i
  rintro z ⟨x,hx,hz⟩
  let i : W := ⟨profile x,Set.mem_image_of_mem _ hx⟩
  apply Set.mem_biUnion (Set.mem_range_self i)
  exact full_trans (common_orbit (hn _ (hf i)) (hn _ hx) (he i) (h (hf i)) (h hx)) hz

theorem dense_orbit (U : Set (End ℂ V)) (h : U ⊆ C.g) (hn : ∀ x ∈ U, IsNilpotent x)
    {k : ℕ} {a : Fin k → Coordinate V} (hd : denseProjection (complexSaturation C U) a) :
    ∃ x ∈ U, denseProjection (fullSet C x) a := by
  obtain ⟨T,ht,hu,hs⟩ := finite_saturation U h hn
  obtain ⟨x,hx,he⟩ := projection_finite a T ht (fullSet C) fun p hp ↦
    hd p fun z hz ↦ hp z (hs hz)
  exact ⟨x,hu hx,he⟩

end BMSZ.Theory.MixedBound
