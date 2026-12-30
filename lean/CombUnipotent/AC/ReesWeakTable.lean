import CombUnipotent.AC.ReesTopReading
import CombUnipotent.Analysis.IntegralCycleReflectionReading

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (O : OrbitRanks V xs) (M : Type) [AddCommGroup M] [Module (Poly V) M]
    [Module ℂ M] [IsScalarTower ℂ (Poly V) M]

/-- Summing the single layer coefficients over the table gives its weak cycle. -/
theorem weak_table_sum (m : ℕ) :
    (∑ i : O.points, ∑ n ∈ Finset.range m,
      Finsupp.single i.val
        (finrank ℂ (Fibre (Layer M O.ideal n) (O.matrix i.val)) : ℤ)) =
      O.weak M m := by
  classical
  have hinner (i : O.points) :
      (∑ n ∈ Finset.range m,
          Finsupp.single i.val
            (finrank ℂ (Fibre (Layer M O.ideal n) (O.matrix i.val)) : ℤ)) =
        Finsupp.single i.val
          (∑ n ∈ Finset.range m,
            (finrank ℂ (Fibre (Layer M O.ideal n) (O.matrix i.val)) : ℤ)) :=
    (map_sum (Finsupp.singleAddHom i.val)
      (fun n : ℕ ↦
        (finrank ℂ (Fibre (Layer M O.ideal n) (O.matrix i.val)) : ℤ))
      (Finset.range m)).symm
  calc
    _ = ∑ i : O.points, Finsupp.single i.val
          (∑ n ∈ Finset.range m,
            (finrank ℂ (Fibre (Layer M O.ideal n) (O.matrix i.val)) : ℤ)) :=
        Finset.sum_congr rfl (fun i _ ↦ hinner i)
    _ = ∑ j ∈ O.points, Finsupp.single j
          (∑ k ∈ Finset.range m,
            (finrank ℂ (Fibre (Layer M O.ideal k) (O.matrix j)) : ℤ)) :=
        Finset.sum_attach O.points
          (fun j ↦ Finsupp.single j
            (∑ n ∈ Finset.range m,
              (finrank ℂ (Fibre (Layer M O.ideal n) (O.matrix j)) : ℤ)))
    _ = O.weak M m := rfl

end BMSZ.AC.Rees
