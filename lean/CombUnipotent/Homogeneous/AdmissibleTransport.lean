import CombUnipotent.Homogeneous.AdmissibleBundle

/-! # Admissibility under an equivariant bundle isomorphism -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}

theorem AdmissibleEntry.equiv_iff
    {A B : Stabilizer.Entry (Stabilizer.groupAt s O) (Stabilizer.coordinates s)}
    (h : A.base = B.base) (e : A.space ≃ₗ[ℂ] B.space)
    (he : ∀ g (ha : g ∈ Stabilizer.groupAt s O A.base) (hb : g ∈ Stabilizer.groupAt s O B.base) v,
      e (A.action ⟨g,ha⟩ v) = B.action ⟨g,hb⟩ (e v)) :
    AdmissibleEntry s O A ↔ AdmissibleEntry s O B := by
  rcases A with ⟨i,m,ρ,hρ⟩
  rcases B with ⟨j,n,τ,hτ⟩
  change i = j at h
  subst j
  exact AdmissibleFibre.equiv_iff e (fun g ↦ he g.val g.property g.property)

theorem admissible_iso_iff [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s)
    {E F : ClassicalBundle O s} (f : E.Hom F) (h : Function.Bijective (f.app E.basepoint)) :
    AdmissibleBundle E ↔ AdmissibleBundle F := by
  rw [admissible_fibre_iff hs,admissible_fibre_iff hs]
  exact AdmissibleEntry.equiv_iff f.same (LinearEquiv.ofBijective _ h)
    (f.evaluate (classical_family O hs)).comm

theorem admissible_bijective_iff [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s)
    {E F : ClassicalBundle O s} (f : E.Hom F) (hi : f.Injective) (he : f.Surjective) :
    AdmissibleBundle E ↔ AdmissibleBundle F :=
  admissible_iso_iff hs f ⟨hi _,he _⟩

end BMSZ.Homogeneous
