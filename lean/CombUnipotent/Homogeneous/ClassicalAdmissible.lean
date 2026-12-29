import CombUnipotent.Homogeneous.ComplexAdmissible

/-! # The disjoint union in (4.8) on the nilpotent orbits of a classical space -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {b : Analysis.Kind}

variable [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (hb : Realizes C b)

open scoped TensorProduct

/-- All admissible orbit classes, parametrized without repetitions. -/
def datumEquiv (hx : ∀ i : O.points, O.matrix i ∈ C.p) (hb : Realizes C b) :
    Stabilizer.Data s O ≃ admissiblePoints s O := by
  let f : Stabilizer.Data s O → admissiblePoints s O := fun e ↦ ⟨linePoint hs e,linePoint_mem hs e⟩
  refine Equiv.ofBijective f ⟨fun e d he ↦ linePoint_injective hs (congrArg Subtype.val he),?_⟩
  rintro ⟨z,hz⟩
  rw [admissible_points hs hb hx] at hz
  obtain ⟨e,rfl⟩ := hz
  exact ⟨e,rfl⟩

theorem datumEquiv_val (hx : ∀ i : O.points, O.matrix i ∈ C.p) (e : Stabilizer.Data s O) :
    (datumEquiv hs hx hb e).val = linePoint hs e := rfl

abbrev classicalAOD (s : Cover G C) (xs : DualPart) : Set (Classes (orbitBundles s xs)) :=
  admissiblePoints s (orbitRanks C xs)

def classicalDatum (hb : Realizes C b) (xs : DualPart) :
    Stabilizer.Data s (orbitRanks C xs) ≃ classicalAOD s xs :=
  datumEquiv hs ((orbitRanks_placed C xs).index s).slice hb

theorem classicalDatum_val (e : Stabilizer.Data s (orbitRanks C xs)) :
    (classicalDatum hs hb xs e).val = linePoint hs e := rfl

include hb in
theorem classical_admissible (z : Classes (orbitBundles s xs)) :
    z ∈ classicalAOD s xs ↔ ∃ (i : (orbitRanks C xs).points)
      (e : Cycle.Datum s ((orbitRanks C xs).matrix i)),
        classicalComplex hs xs z = (1 : ℂ) ⊗ₜ[ℤ] Stabilizer.atom e :=
  admissible_points_complex hs hb ((orbitRanks_placed C xs).index s).slice z

include hb in
theorem classical_admissible_sum (z : Classes (orbitBundles s xs)) :
    z ∈ AddSubmonoid.closure (classicalAOD s xs) ↔
      ∃ a ∈ Stabilizer.admissibleCone s (orbitRanks C xs),
        (1 : ℂ) ⊗ₜ[ℤ] a = classicalComplex hs xs z :=
  complexCone_fibre hs hb ((orbitRanks_placed C xs).index s).slice z

end BMSZ.Homogeneous
