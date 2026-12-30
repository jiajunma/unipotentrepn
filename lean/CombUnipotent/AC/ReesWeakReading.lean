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
    [IsNoetherian (Poly V) M]

/-- A vanishing ideal power on a Noetherian module supplies a finite reading. -/
theorem reads_of_value {m : ℕ} {w : SYD.Cycle} (hm : power M O.ideal m = ⊥) (hw : w = O.weak M m) : O.reads M w := by
  refine ⟨m, hm, ?_, hw⟩
  intro k hk
  have : Module.Finite (Poly V) (power M O.ideal k) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  infer_instance

end BMSZ.AC.Rees
