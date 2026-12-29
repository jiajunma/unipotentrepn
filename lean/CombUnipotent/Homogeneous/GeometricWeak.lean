import CombUnipotent.Homogeneous.GeometricReading

/-! # The actual fibre ranks of the recursive cycle and the result of forgetting marks -/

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

variable (h : MatchesPaint C p)

open Stabilizer

/-- The integral geometric class before complexification. -/
def geometricIntegral := fixedClass h.1 (paintShape p) (geometricTerms h)

theorem geometricIntegral_read :
    readsIntegral (O := orbitRanks C (paintShape p)) (dataCover_classical C p.kind)
      p.kind (SquareRoot.root C p.kind) (geometricIntegral h) p.cycle := by
  rw [← geometricTerms_marks h]
  exact fixedClass_read h.1 (geometricTerms_nonneg h)

theorem geometricCycle_read :
    readsCycle (O := orbitRanks C (paintShape p)) (dataCover_classical C p.kind)
      p.kind (SquareRoot.root C p.kind) (geometricCycle h) p.cycle := by
  rw [← geometricTerms_marks h]
  exact fixedValue_read h.1 (geometricTerms_nonneg h)

theorem geometricCycle_weak :
    (rankMap (orbitRanks C (paintShape p))).baseChange ℂ
      (complexRank (orbitBundles (dataCover C p.kind) (paintShape p)) (geometricCycle h)) =
        (1 : ℂ) ⊗ₜ[ℤ] MYD.forget p.cycle :=
  cycle_forget _ ((orbitRanks_placed C _).index _) (geometricCycle_read h)

theorem geometricIntegral_rank (i : (orbitRanks C (paintShape p)).points) :
    (orbitBundles (dataCover C p.kind) (paintShape p)).weak (geometricIntegral h) i =
      MYD.forget p.cycle i.val := by
  rw [← integral_forget _ ((orbitRanks_placed C _).index _) (geometricIntegral_read h)]
  exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ _).symm

theorem geometricIntegral_le_one (i : (orbitRanks C (paintShape p)).points) :
    (orbitBundles (dataCover C p.kind) (paintShape p)).weak (geometricIntegral h) i ≤ 1 := by
  rw [geometricIntegral_rank]
  exact (paint_multiplicity p).weak_le_one _

end BMSZ.Homogeneous
