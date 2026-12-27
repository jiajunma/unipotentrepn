import CombUnipotent.Analysis.IntegralCompactTransfer
import CombUnipotent.Analysis.IntegralCycleFormula

/-! # Forgetting a reduced fibre character and the weak cycle on a thickening -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Reduced
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open BMSZ.Orbit BMSZ.Orbit.MYD _root_.ILS
universe u
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K → G} {xs : DualPart}
  {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {w : K → M →+ M} {v : G → M →+ M} {O : OrbitRanks V xs}

/-- The orbit list and the total dimension of each reduced fibre. -/
structure Forgets (R : Reduced.{u} s xs MarkedCycle) (O : OrbitRanks V xs) : Prop where
  ideal : O.ideal = output Q xs
  rank : ∀ {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] [IsNoetherian (Poly V) M]
    {v : G → M →+ M} (d : Compatible s v), d.Algebraic →
    output Q xs ≤ Module.annihilator (Poly V) M →
    forget (R.value d) = ∑ j ∈ O.points, Finsupp.single j
      (finrank ℂ (Fibre M (O.matrix j)) : ℤ)

variable [FiniteDimensional ℂ V] {R : Reduced.{u} s xs MarkedCycle}
    (h : R.Forgets O) (hρ : Covers s ρ)

include h in
theorem Forgets.layer [IsNoetherian (Poly V) M] (d : Compatible s v) (hd : d.Algebraic)
    (hv : ((R.associated hρ).via ρ).valid v) (hs : Preserves v (output Q xs)) (n : ℕ) :
    forget (((R.associated hρ).via ρ).value (hs.action n)) =
      ∑ j ∈ O.points, Finsupp.single j
        (finrank ℂ (Fibre (Layer M (output Q xs) n) (O.matrix j)) : ℤ) := by
  have : Module.Finite (Poly V) (power M (output Q xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have hz := layer_killed M (output Q xs) n
  have ha := hd.layer hs n
  exact (congrArg forget (R.thin hρ ha (Associated.valid_layer hv hs n) hz)).trans
    (h.rank _ ha hz)

end BMSZ.Analysis.SectionTen.Moment.Cycle.Reduced
