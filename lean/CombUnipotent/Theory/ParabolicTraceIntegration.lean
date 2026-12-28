import CombUnipotent.Theory.ParabolicTraceLevi
import CombUnipotent.Theory.InducedUnitaryHaar

/-! # The compact integral on the same parabolic and the same Haar measures -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

open InducedUnitary
namespace Factors
variable (d : Factors p)
variable [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem ambient_right : d.dg.IsMulRightInvariant := by
  rw [← Measure.inv_eq_self d.dg]
  infer_instance

def integration : Decomposition d.P d.dk := by
  let _ := d.compact
  let _ := d.ambient_right
  exact ofHaar d.closed d.cover d.dk d.dg

theorem integration_apply (a : d.P) :
    letI : LocallyCompactSpace d.P := d.closed.locallyCompactSpace
    d.integration.δ a = (Measure.modularCharacter a : ℝ) := by
  let _ := d.compact
  let _ := d.ambient_right
  exact ofHaar_modulus d.closed d.cover d.dk d.dg a

def twist (m : M) (n : p.N) : p.N := ⟨_,d.normal m n⟩

/-- The standard convention uses the pushforward by inverse conjugation. -/
def Scales : Prop :=
  ∀ m, d.dn.map (d.twist m) = (p.modulus m).toNNReal • d.dn

omit [T2Space G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem twist_continuous (m : M) : Continuous (d.twist m) :=
  ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _

end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
