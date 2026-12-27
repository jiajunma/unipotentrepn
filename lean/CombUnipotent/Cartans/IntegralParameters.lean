import CombUnipotent.Cartans.RealCharts
import CombUnipotent.Cartans.IntegralList
import CombUnipotent.Cartans.RealOrbits

/-! # Recovering the seven-input packet comparison from Cartan representatives -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H Y Z : Type} [Group G] [Group H] {j : G ≃* H} {a : Y → Z}
  {U : Z → Row G} {V : Y → Row H}

namespace RealCharts
variable (D : RealCharts j U V a)

def compare {R : Row H} (F : CosetMatch id V R) : CosetMatch j U R where
  equiv := D.equiv.symm.trans F.equiv
  action z x g := by
    change F.equiv (D.equiv.symm (PointsOf.move U g ⟨z,x⟩)) = _
    rw [inverse]
    exact F.action _ _ _
  sign z x g k l hk hl := by
    rw [← Line.weight_fixed _ hk,← Line.weight_fixed _ hl]
    exact (D.inverse_value g ⟨z,x⟩).trans (F.local_eq _ _ (j g))

include D in
theorem transport {R : Option (Row H)} (h : Matched id V R) : Matched j U R := by
  cases R with
  | none =>
    have : IsEmpty Y := h
    exact ⟨fun z ↦ isEmptyElim (D.equiv.symm ⟨z,QuotientGroup.mk 1⟩).1⟩
  | some R =>
    obtain ⟨F⟩ := h
    exact ⟨D.compare F⟩

end RealCharts

namespace OrbitTable

variable {xs : DualPart} {s : Kind} {i : Branch} {z : Signs}
  {h : DualOrbit xs (root s)} (T : OrbitTable G)

/-- The real Cartan data before character formulas. For each discrete choice the
integral orbits specify representatives, their stabilizers, and their signs. -/
def Representatives (e : G ≃* integralPair xs s) (h : DualOrbit xs (root s)) (i : Branch)
    (z : Signs) : Prop :=
  if Fits xs s z then
    ∃ π : T.C → SourceIndex s (reduced xs s z), ∀ k,
      let L := IntegralTerms.list h i (reduced xs s z) k
      ∃ a : L.Index → {c // π c = k},
        Nonempty (RealCharts e (fun c ↦ T.row c.val) L.row a)
  else IsEmpty T.C

variable {T}

theorem Representatives.parameters {e : G ≃* integralPair xs s}
    (hr : T.Representatives e h i z) : T.Parameters e h i z := by
  unfold Representatives at hr
  unfold Parameters
  split
  · next hf =>
    rw [ite_eq_left hf] at hr
    obtain ⟨π,hπ⟩ := hr
    refine ⟨π,fun k ↦ ?_⟩
    obtain ⟨a,⟨D⟩⟩ := hπ k
    exact D.transport (IntegralTerms.list h i (reduced xs s z) k).comparison
  · next hf => rwa [ite_eq_right hf] at hr

end OrbitTable

end BMSZ.Counting.Cartans
