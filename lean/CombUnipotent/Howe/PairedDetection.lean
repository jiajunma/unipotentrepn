import CombUnipotent.Howe.PairedQuotients
import CombUnipotent.Howe.TensorDetection
import CombUnipotent.Analysis.NativeAdmissible
import CombUnipotent.Analysis.NativeTheta

/-! # Recovering a map to the completed product from its continuous slices -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodCoinvariant Theory.InducedUnitary
open BMSZ.Howe.Tensor

attribute [local instance] dk_compact dk_count dk_open dk_finite dk_inv dk_right

variable {S A : ClassicalGroup} {d : A.CoverData}
  {X : Action A.G} {Y : Action S.G}

/-- The native compact group sees the whole completed product. -/
theorem tensor_detect (hx : CasselmanWallach d (operators X))
    [PolynormableSpace ℂ Y.V] [FirstCountableTopology Y.V]
    [@CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _)]
    (z : CompletedTensor Y.V X.V)
    (hz : ∀ L : X.V →L[ℂ] ℂ,
      letI : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
      letI : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
      slice L z = 0) : z = 0 := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have := hx.poly
  have := hx.count
  have := hx.complete
  exact BMSZ.Howe.Tensor.detect A.dk A.native.separates (i := A.native.K.subtype)
    (π := operators X) (fun x ↦ (hx.strong x).comp continuous_subtypeVal.inv) hx.admissible z hz

namespace SchrödingerPair
variable {P : SchrödingerPair S A} (hx : CasselmanWallach P.source (operators X))
  (hy : CasselmanWallach P.target (operators Y))
  {f : P.howePair.W.V →L[ℂ] (tensor Y X).V} (hf : P.howePair.W.Intertwines (tensor Y X) f)

def pairedSlices : P.howePair.Slices X Y := by
  have := hx.poly
  have := hy.poly
  have := hx.complete
  have := hy.complete
  exact Pair.Slices.of_map (P := P.howePair) (X := X) (Y := Y) f hf

theorem paired_nonzero (hn : ∃ w, f w ≠ 0) : (pairedSlices hx hy hf).Nonzero := by
  have := hy.poly
  have := hy.count
  have := hy.complete
  obtain ⟨w,hw⟩ := hn
  by_contra h
  apply hw
  exact tensor_detect (Y := Y) hx (f w) fun L ↦
    Classical.byContradiction fun e ↦ h ⟨L,w,e⟩

theorem paired_multiple {g : P.howePair.W.V →L[ℂ] (tensor Y X).V}
    (hg : P.howePair.W.Intertwines (tensor Y X) g) {c : ℂ}
    (he : ∀ L w, (pairedSlices hx hy hg).B L w = c • (pairedSlices hx hy hf).B L w) :
    ∀ w, g w = c • f w := by
  have := hy.poly
  have := hy.count
  have := hy.complete
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  intro w
  apply sub_eq_zero.mp
  apply tensor_detect (Y := Y) hx
  intro L
  let z : CompletedTensor Y.V X.V := g w
  let t : CompletedTensor Y.V X.V := f w
  change slice L (z - c • t) = 0
  rw [map_sub,map_smul,sub_eq_zero]
  exact he L w

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
