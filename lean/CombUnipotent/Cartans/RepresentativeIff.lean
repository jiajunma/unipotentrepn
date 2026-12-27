import CombUnipotent.Cartans.RecoveredCharts
import CombUnipotent.Cartans.IntegralCoordinates
import CombUnipotent.Cartans.IntegralParameters

/-! # Equivalence of the two formulations of the real Cartan input -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H Z : Type} [Group G] [Group H] {j : G ≃* H}

theorem Refinement.recover {U : Z → Row G} {R : Option (Row H)}
    {D : Refinement R} (h : D.InCoordinates) (hm : Matched j U R) :
    ∃ a : D.Index → Z, Nonempty (RealCharts j U D.row a) := by
  cases R with
  | none =>
    have : IsEmpty D.Index := D.comparison
    have : IsEmpty Z := hm
    exact ⟨fun z ↦ isEmptyElim z,⟨fun z ↦ isEmptyElim z⟩⟩
  | some R =>
    obtain ⟨E⟩ := hm
    obtain ⟨F⟩ := D.comparison
    let q := F.compare (e := j) E
    exact ⟨q.owner,⟨q.charts h⟩⟩

namespace OrbitTable

variable {xs : DualPart} {s : Kind} {i : Branch} {z : Signs}
  {h : DualOrbit xs (root s)} {T : OrbitTable G} {e : G ≃* integralPair xs s}

theorem Parameters.representatives (hp : T.Parameters e h i z) :
    T.Representatives e h i z := by
  unfold Parameters at hp
  unfold Representatives
  split
  · next hf =>
    rw [ite_eq_left hf] at hp
    obtain ⟨π,hπ⟩ := hp
    exact ⟨π,fun k ↦ Refinement.recover
      (IntegralTerms.coordinates h i (reduced xs s z) k) (hπ k)⟩
  · next hf => rwa [ite_eq_right hf] at hp

/-- No strengthening of the real-group assumptions, including excluded forms. -/
theorem representatives_iff : T.Representatives e h i z ↔ T.Parameters e h i z :=
  ⟨Representatives.parameters,Parameters.representatives⟩

end OrbitTable

end BMSZ.Counting.Cartans
