import CombUnipotent.Howe.PreservedImage
import CombUnipotent.Howe.PairNativeColumns
import CombUnipotent.Howe.PairedDetection

/-!
# A pure column in the image of a map to a paired representation

A nonzero finite rank operator on the simple factor is obtained by
detecting one matrix coefficient on the compact group. Passing to
minimum positive rank gives a line with a normalized functional.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodCoinvariant Theory.InducedUnitary
open Symplectic BMSZ.Howe BMSZ.Howe.Tensor OpenCell.Closure OpenCell.Frechet
open MeasureTheory QuotientDual

attribute [local instance] dk_compact dk_count dk_open dk_finite dk_inv dk_right
  Two.model_poly

variable {S A : ClassicalGroup} {d : A.CoverData} {X : Action A.G} {Y : Action S.G}

theorem nonzero_average (hx : CasselmanWallach d (operators X)) (hn : Nontrivial X.V) :
    ∃ (κ : A.native.K → ℂ) (T : X.V →L[ℂ] X.V), Continuous κ ∧
      FiniteDimensional ℂ (LinearMap.range T.toLinearMap) ∧
      (∀ x, Represents A.dk (fun k ↦ κ k • operators X k.val x) (T x)) ∧ ∃ x, T x ≠ 0 := by
  have := hx.poly
  have := Moment.separating (X := X.V)
  obtain ⟨x,hx'⟩ := exists_ne (0 : X.V)
  obtain ⟨L,hL⟩ := SeparatingDual.exists_eq_one (R := ℂ) hx'
  by_contra h
  have hc : Continuous fun k : A.native.K ↦ L (operators X k.val x) :=
    L.continuous.comp ((hx.strong x).comp continuous_subtypeVal)
  have he := OpenCell.Kernels.detect (dk := A.dk) A.native.separates hc (fun κ hk hf ↦ by
    obtain ⟨T,ht,ha⟩ := forward_average hx hk hf
    have hh : T x = 0 := Classical.byContradiction fun e ↦ h ⟨κ,T,hk,ht,ha,x,e⟩
    have hz := (ha x L).2
    rw [hh,map_zero] at hz
    simpa only [map_smul,smul_eq_mul] using hz.symm) 1
  change L (operators X 1 x) = 0 at he
  rw [map_one] at he
  exact one_ne_zero (hL.symm.trans he)

namespace SchrödingerPair

variable {P : SchrödingerPair S A} (hx : CasselmanWallach P.source (operators X))
  (hy : CasselmanWallach P.target (operators Y))
  {f : P.howePair.W.V →L[ℂ] (tensor Y X).V} (hf : P.howePair.W.Intertwines (tensor Y X) f)

theorem image_column (sx : X.Simple) :
    ∃ (L : X.V →L[ℂ] ℂ) (x y : X.V), x ≠ 0 ∧ L y = 1 ∧
      ∀ w, ∃ v, f v = pureTensor ((pairedSlices hx hy hf).B L w) x := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have := hx.poly
  have := hx.count
  have := hx.complete
  have := hy.poly
  have := hy.count
  have := hy.complete
  have := Moment.separating (X := X.V)
  let t : Model P.dim →L[ℂ] CompletedTensor Y.V X.V := f
  let D := LinearMap.range t.toLinearMap
  have he (g : A.G) (w : Model P.dim) :
      t (P.sourceOperators g w) = OpenCell.Closure.right Y.V (operators X g) (t w) := by
    have h := hf (1,g) w
    change t (P.sourceOperators g w) =
      CompletedTensor.map (operators Y 1) (operators X g) (t w) at h
    rw [map_one] at h
    exact h
  obtain ⟨κ,T,hk,ht,ha,hne⟩ := nonzero_average hx sx.1
  have hm : T ∈ preserving D := preserving_average A.dk t P.compactSource
    (fun k ↦ operators X k.val) P.sourceStrong (fun x ↦ (hx.strong x).comp continuous_subtypeVal)
    (fun k ↦ he k.val) hk ha
  have hg (g : A.G) : operators X g ∈ preserving D := by
    rintro _ ⟨w,rfl⟩
    exact ⟨P.sourceOperators g w,he g w⟩
  obtain ⟨R,hr,L,x,y,hx',hl,hh⟩ := rank_one_image (operators X) sx.2
    (preserving D) ⟨T,hm,hne,ht⟩ (fun _ h g ↦
      preserving_sub (preserving_comp h (preserving_comp (hg g) h)) h)
  refine ⟨L,x,y,hx',hl,fun w ↦ ?_⟩
  have h := hr (t w) (LinearMap.mem_range_self _ w)
  rw [right_rank_one R L x hh] at h
  exact h

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
