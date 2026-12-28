import CombUnipotent.Theory.MixedParameterLinearGroup
import CombUnipotent.Theory.InducedUnitaryHaar

/-! # The compact integral on the two standard general linear groups -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

open Reduction Orbit
open Analysis.SectionTen

variable (q : Bool) (xs : DualPart)

theorem right : (Measure.haar (G := GLUnitary.Group q xs)).IsMulRightInvariant := by
  constructor
  intro g
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul,
    show Measure.modularCharacterFun g = 1 from (parabolic_compact q xs g).2,one_smul]

theorem compactRight : (Measure.haar (G := K q xs)).IsMulRightInvariant := by
  let : SecondCountableTopology (K q xs) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact InductionStep.compact_right _

theorem cover (g : GLUnitary.Group q xs) :
    ∃ p : GLUnitary.parabolic q xs, ∃ k : K q xs, p.val * k.val = g :=
  (parabolic_compact q xs g).1

def integral : Integration q xs := by
  let _ := compactRight q xs
  let _ := right q xs
  exact InducedUnitary.ofHaar (closed q xs) (cover q xs)
    (Measure.haar (G := K q xs)) (Measure.haar (G := GLUnitary.Group q xs))

theorem integral_modulus (a : GLUnitary.parabolic q xs) :
    letI : LocallyCompactSpace (GLUnitary.parabolic q xs) := (closed q xs).locallyCompactSpace
    (integral q xs).δ a = (Measure.modularCharacter a : ℝ) := by
  let _ := compactRight q xs
  let _ := right q xs
  exact InducedUnitary.ofHaar_modulus (closed q xs) (cover q xs)
    (Measure.haar (G := K q xs)) (Measure.haar (G := GLUnitary.Group q xs)) a

end BMSZ.Theory.MixedParameter.Segment
