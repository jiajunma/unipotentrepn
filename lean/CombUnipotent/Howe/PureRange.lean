import CombUnipotent.Howe.OntoSlice
import CombUnipotent.Howe.ImageColumn
import CombUnipotent.Howe.DenseGraph

/-!
# Lifting all elementary tensors through the paired map

Fix the first factor. The inverse image of the resulting column is a
closed invariant relation in the oscillator times the simple factor.
Its second projection is closed by strictness. One nonzero vector
in the projection therefore suffices, even when the first factor is zero.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open BMSZ.Howe BMSZ.Howe.Scale StarExact QuotientDual
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y : Action S.G} (hx : CasselmanWallach P.source (operators X))
  (hy : CasselmanWallach P.target (operators Y))
  {f : P.howePair.W.V →L[ℂ] (tensor Y X).V} (hf : P.howePair.W.Intertwines (tensor Y X) f)

include hx hf in
theorem complete_column (sx : X.Simple) (y : Y.V) {x : X.V} (hn : x ≠ 0)
    (he : ∃ v, f v = pureTensor y x) : ∀ z, ∃ v, f v = pureTensor y z := by
  let E := Model P.dim
  let t : E →L[ℂ] CompletedTensor Y.V X.V := f
  let R := t.comp (ContinuousLinearMap.fst ℂ E X.V)
  let M : X.V →L[ℂ] CompletedTensor Y.V X.V :=
    ⟨CompletedTensor.pure y,continuous_pureTensor.comp (continuous_const.prodMk continuous_id)⟩
  let T := M.comp (ContinuousLinearMap.snd ℂ E X.V)
  let L := R.toLinearMap.eqLocus T.toLinearMap
  have hc : IsClosed (L : Set (E × X.V)) := isClosed_eq R.continuous T.continuous
  have hi (g) (w : E × X.V) (hw : w ∈ L) :
      paired P.sourceOperators (operators X) g w ∈ L := by
    change f (P.howePair.W.act (1,g) w.1) = pureTensor y (X.act g w.2)
    change f w.1 = pureTensor y w.2 at hw
    refine (hf (1,g) w.1).trans ?_
    refine (congrArg ((tensor Y X).act (1,g)) hw).trans ?_
    refine (tensor_pure (X := Y) (Y := X) (1,g) y w.2).trans ?_
    change pureTensor (Y.act 1 y) (X.act g w.2) = _
    rw [map_one]
    rfl
  have a := restricted_smooth (paired_smooth P.source_moderate hx.toSmoothModerate) L hc hi
  let p := (ContinuousLinearMap.snd ℂ E X.V).comp L.subtypeL
  have hp := closed_image P.source a hx p (fun _ _ ↦ rfl)
  have hr : LinearMap.range p.toLinearMap = ⊤ := by
    refine (sx.2 _ hp ?_).resolve_left ?_
    · rintro g _ ⟨w,rfl⟩
      exact ⟨⟨_,hi g w.val w.prop⟩,rfl⟩
    intro h
    obtain ⟨v,hv⟩ := he
    have hmem : x ∈ LinearMap.range p.toLinearMap := ⟨⟨(v,x),hv⟩,rfl⟩
    exact hn (show x ∈ (⊥ : Submodule ℂ X.V) from h ▸ hmem)
  intro z
  obtain ⟨⟨⟨v,z⟩,h⟩,rfl⟩ := LinearMap.range_eq_top.mp hr z
  exact ⟨v,h⟩

theorem pure_range (sx : X.Simple) (b : P.howePair.OpenJoint U Y)
    (hb : ∀ u, ∃ K, ∀ w, b.restrict.B u w = (pairedSlices hx hy hf).B K w) :
    ∀ y x, ∃ w, f w = pureTensor y x := by
  obtain ⟨L,x,z,hx',hl,h⟩ := image_column hx hy hf sx
  intro y
  obtain ⟨w,rfl⟩ := onto_slice b sx hy (pairedSlices hx hy hf) hb L hl y
  exact complete_column hx hf sx _ hx' (h w)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
