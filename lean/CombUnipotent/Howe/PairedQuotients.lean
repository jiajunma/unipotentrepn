import CombUnipotent.Howe.PairSlices
import CombUnipotent.Howe.TensorSlice

/-!
# Paired occurrence for the continuous oscillator action

The order of the two factors follows the action on the oscillator.
The Hom condition is imposed on all vectors of the completed product.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair
open InducedUnitary Analysis Analysis.CompletedTensor
open BMSZ.Howe.Tensor

def Paired (P : Pair) (X : Action P.source.G) (Y : Action P.target.G) : Prop :=
  X ∈ P.source.cw ∧ X.Simple ∧ Y ∈ P.target.cw ∧ Y.Simple ∧
    ∃ f : P.W.V →L[ℂ] (tensor Y X).V, P.W.Intertwines (tensor Y X) f ∧ ∃ w, f w ≠ 0

structure PairedHowe (P : Pair) : Prop where
  target : ∀ {X Y Z}, P.Paired X Y → P.Paired X Z → Isomorphic Y Z
  source : ∀ {X U Y}, P.Paired X Y → P.Paired U Y → Isomorphic X U
  multiplicity : ∀ {X Y}, X ∈ P.source.cw → X.Simple → Y ∈ P.target.cw → Y.Simple →
    P.W.AtMostOne (tensor Y X)

variable {P : Pair} {X : Action P.source.G} {Y : Action P.target.G}

namespace Slices

def evaluate {E F W : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace ℂ E] [CompleteSpace E] [T2Space E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (f : W →L[ℂ] CompletedTensor E F) :
    (F →L[ℂ] ℂ) →ₗ[ℂ] W →ₗ[ℂ] E where
  toFun L := ((slice L).comp f).toLinearMap
  map_add' L M := by
    rw [map_add]
    rfl
  map_smul' c L := by
    rw [map_smul]
    rfl

/-- The two families attached to an actual intertwining operator. -/
def of_map [PolynormableSpace ℂ X.V] [PolynormableSpace ℂ Y.V]
    [@CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _)]
    [@CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _)]
    (f : P.W.V →L[ℂ] (tensor Y X).V) (hf : P.W.Intertwines (tensor Y X) f) :
    P.Slices X Y := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  let t : P.W.V →L[ℂ] CompletedTensor Y.V X.V := f
  refine ⟨evaluate t,evaluate (swap.comp t),fun L ↦ ((slice L).comp t).continuous,
    fun M ↦ ((slice M).comp (swap.comp t)).continuous,fun L M w ↦ slice_swap M L (t w),?_,?_⟩
  · intro g h L w
    change slice L (t (P.W.act (g,h) w)) = _
    have he : t (P.W.act (g,h) w) = CompletedTensor.map (operators Y g) (operators X h) (t w) :=
      hf (g,h) w
    rw [he,slice_map]
    rfl
  intro g h M w
  change slice M (swap (t (P.W.act (g,h) w))) = _
  have he : t (P.W.act (g,h) w) = CompletedTensor.map (operators Y g) (operators X h) (t w) :=
    hf (g,h) w
  rw [he,BMSZ.Howe.Tensor.swap_map,slice_map]
  rfl

end Slices
end BMSZ.Theory.GoodCoinvariant.Pair
