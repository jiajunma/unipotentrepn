import CombUnipotent.Homogeneous.FixedPoints
import CombUnipotent.Orbit.ComplexExistence

/-! # Matrix orbits supporting the actual geometric summands -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

variable {p : Paint xs} {t : Paint (x :: xs)}

variable (hb : Realizes C b) {u : FixedData C b xs}

/-- The full complex compact orbit of the matrix underlying an admissible class. -/
def fixedBase (z : fixedPoints C b xs) : Set (Module.End ℂ V) :=
  matrixOrbit C ((orbitRanks C xs).matrix (fixedOrbit hb z))

theorem fixedBase_nonempty (z : fixedPoints C b xs) : (fixedBase hb z).Nonempty :=
  ⟨_,1,C.complexK.one_mem,rfl⟩

theorem fixedBase_mem {z : fixedPoints C b xs} {y : Module.End ℂ V} (hy : y ∈ fixedBase hb z) :
    y ∈ C.p ∧ HasColumns y xs := by
  obtain ⟨g,hg,rfl⟩ := hy
  let i := fixedOrbit hb z
  exact ⟨C.conj_mem_p hg ((orbitRanks_placed C xs).2 i i.prop).1,
    ((orbitRanks C xs).column i i.prop).conj g⟩

theorem fixedBase_rank (z : fixedPoints C b xs) :
    complexRank (orbitBundles (dataCover C b) xs) z.val =
      (1 : ℂ) ⊗ₜ[ℤ] Finsupp.single (fixedOrbit hb z) (1 : ℤ) :=
  label_rank (dataCover_classical C b) hb ((orbitRanks_placed C xs).index _) z

theorem fixedOrbit_eq {z w : fixedPoints C b xs} {y : Module.End ℂ V}
    (hz : y ∈ fixedBase hb z) (hw : y ∈ fixedBase hb w) :
    fixedOrbit hb z = fixedOrbit hb w := by
  obtain ⟨hp,hc⟩ := fixedBase_mem hb hz
  exact (one_base hp hc).unique hz hw

theorem fixedBase_disjoint (hm : MYD.MultiplicityFree (fixedMarks hb xs u)) :
    (↑u.support : Set (fixedPoints C b xs)).PairwiseDisjoint (fixedBase hb) := by
  intro z hz w hw hne
  apply Set.disjoint_left.mpr
  intro y hy ha
  exact hne (fixedOrbit_injective hb hm hz hw (fixedOrbit_eq hb hy ha))

end BMSZ.Homogeneous
