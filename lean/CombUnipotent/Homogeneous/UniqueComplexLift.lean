import CombUnipotent.Homogeneous.EqualColumnsLift
import CombUnipotent.Homogeneous.GeometricAdmissibility

/-! # The unique complex lift for a specified source column list -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}
  {A : AC.Generator s ys} {B : AC.Generator (dualCover t) xs}
  {v : AC.KGroup (dualCover t) xs}
  {L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs}

open Stabilizer

open AC.Bundles
variable (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
  (hu : LiftUnique s t ys xs)
  {D D' : GroupOf s ys →ₗ[ℂ] GroupOf (dualCover t) xs}

include hu

theorem unique_complex (hD : Geometric s t ys xs D hs ht)
    (hD' : Geometric s t ys xs D' hs ht) : D = D' := by
  apply AC.Bundles.map_ext
  intro E
  obtain ⟨u,h₁,he⟩ := hD.2.2 E
  obtain ⟨v,h₂,he'⟩ := hD'.2.2 E
  have eq : u = v := by
    funext j
    apply (classicalOrder (dual_classical ht) xs).injective
    exact (hu.1 _ j).unique ((summand_iff ht _ _ _).mp (h₁ j))
      ((summand_iff ht _ _ _).mp (h₂ j))
  rw [he,he',eq]

include hs ht in
theorem complex_lift :
    ∃! D : GroupOf s ys →ₗ[ℂ] GroupOf (dualCover t) xs, Geometric s t ys xs D hs ht := by
  obtain ⟨L,hL,_⟩ := hu.2
  have he := geometric hs ht L (monotone_on_generators L hL) hL
  exact ⟨_,he,fun _ h ↦ unique_complex hs ht hu h he⟩

theorem integral_model (hD : Geometric s t ys xs D hs ht) :
    ∃ L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs,
      AC.OnGenerators L ∧ D = transferComplex hs ht L := by
  obtain ⟨L,hL,_⟩ := hu.2
  exact ⟨L,hL,unique_complex hs ht hu hD (geometric hs ht L (monotone_on_generators L hL) hL)⟩

omit hu in
theorem actual_model (hs : AC.ClassicalCover s) {x : GroupOf s ys}
    (hx : x ∈ Homogeneous.actual (orbitBundles s ys)) :
    ∃ a : AC.KGroup s ys, 0 ≤ a ∧ x = AC.Bundles.extend hs ys a := by
  obtain ⟨a,ha,rfl⟩ := hx
  refine ⟨classicalOrder hs ys a,?_,?_⟩
  · rw [← map_zero (classicalOrder hs ys),map_le_map_iff]
    exact (Fibres.nonneg _).mpr ha
  rw [extend_pure,(classicalOrder hs ys).symm_apply_apply]

end BMSZ.Homogeneous
