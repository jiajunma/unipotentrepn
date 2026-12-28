import CombUnipotent.Theory.MixedParameterLinearFactor

/-! # The linear groups attached to the bad parity partition -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

open Reduction Orbit
variable (q : Bool) (xs : DualPart)

instance locallyCompact : LocallyCompactSpace (GLUnitary.Group q xs) := by
  cases q
  · exact units_local (ι := Slots xs) (R := ℝ)
  · exact units_local (ι := Slots (GLUnitary.quaternionBlocks xs)) (R := Quaternion ℝ)

instance secondCountable : SecondCountableTopology (GLUnitary.Group q xs) := by
  cases q
  · exact units_count (ι := Slots xs) (R := ℝ)
  · exact units_count (ι := Slots (GLUnitary.quaternionBlocks xs)) (R := Quaternion ℝ)

instance ambient : MeasurableSpace (GLUnitary.Group q xs) := borel _
instance ambientBorel : BorelSpace (GLUnitary.Group q xs) := ⟨rfl⟩

theorem closed : IsClosed (GLUnitary.parabolic q xs : Set (GLUnitary.Group q xs)) := by
  cases q
  · exact closed_tri (ι := Slots xs) (R := ℝ) Sigma.fst
  · exact closed_tri (ι := Slots (GLUnitary.quaternionBlocks xs)) (R := Quaternion ℝ) Sigma.fst

theorem parabolic_compact (g : GLUnitary.Group q xs) :
    (∃ p : GLUnitary.parabolic q xs, ∃ k : K q xs, p.val * k.val = g) ∧
      Measure.modularCharacter g = 1 := by
  cases q
  · let : LocallyCompactSpace (GL (Slots xs) ℝ) := locallyCompact false xs
    let : SecondCountableTopology (GL (Slots xs) ℝ) := secondCountable false xs
    let : CompactSpace (embed (Slots xs) ℝ).range := compact false xs
    exact triangular real_norm Sigma.fst (GLUnitary.standard xs ℝ) (fun _ h ↦ h) g
  · let ys := GLUnitary.quaternionBlocks xs
    let : LocallyCompactSpace (GL (Slots ys) (Quaternion ℝ)) := locallyCompact true xs
    let : SecondCountableTopology (GL (Slots ys) (Quaternion ℝ)) := secondCountable true xs
    let : CompactSpace (embed (Slots ys) (Quaternion ℝ)).range := compact true xs
    exact triangular quaternion_norm Sigma.fst
      (GLUnitary.standard ys (Quaternion ℝ)) (fun _ h ↦ h) g

end BMSZ.Theory.MixedParameter.Segment
