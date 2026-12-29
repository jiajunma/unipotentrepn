import CombUnipotent.Howe.PairedDetection
import CombUnipotent.Howe.PairNativeColumns
import CombUnipotent.Howe.PairGraph
import CombUnipotent.Howe.RealDuality

/-!
# Paired Howe duality on the normalized real covers

The target is the completed external tensor product. The same compact
column gives a proper closed relation in either order. Strictness turns
each relation into an isomorphism of the actual Fréchet representations.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair
variable {P : Pair} {X : Action P.source.G} {Y Z : Action P.target.G}

theorem BilateralDegrees.target_iso [SeparatingDual ℂ Y.V] [SeparatingDual ℂ Z.V]
    (D : P.BilateralDegrees) (t : P.target.StrictProjections)
    (hx : X ∈ P.source.cw) (sx : X.Simple) (hy : Y ∈ P.target.cw) (sy : Y.Simple)
    (hz : Z ∈ P.target.cw) (sz : Z.Simple)
    {b : P.Slices X Y} {a : P.Slices X Z} (hb : b.Nonzero) (ha : a.Nonzero) :
    Isomorphic Y Z := by
  obtain ⟨R,_⟩ := b.target_relation D a hx sx hy hz hb ha
  exact R.isomorphic t hy hz sy sz

end BMSZ.Theory.GoodCoinvariant.Pair

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary
variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {X U : Action A.G} {Y Z : Action S.G}

theorem paired_target (h : P.howePair.Paired X Y) (k : P.howePair.Paired X Z) :
    Isomorphic Y Z := by
  obtain ⟨hx,sx,hy,sy,f,hf,hn⟩ := h
  obtain ⟨_,_,hz,sz,g,hg,hm⟩ := k
  change CasselmanWallach P.source (operators X) at hx
  change CasselmanWallach P.target (operators Y) at hy
  change CasselmanWallach P.target (operators Z) at hz
  have := hy.poly
  have := hz.poly
  have := Moment.separating (X := Y.V)
  have := Moment.separating (X := Z.V)
  obtain ⟨D⟩ := P.bilateral_degrees
  exact D.target_iso (strict_projections P.target) hx sx hy sy hz sz
    (paired_nonzero hx hy hf hn) (paired_nonzero hx hz hg hm)

theorem paired_source (h : P.howePair.Paired X Y) (k : P.howePair.Paired U Y) :
    Isomorphic X U := by
  obtain ⟨hx,sx,hy,sy,f,hf,hn⟩ := h
  obtain ⟨hu,su,_,_,g,hg,hm⟩ := k
  change CasselmanWallach P.source (operators X) at hx
  change CasselmanWallach P.source (operators U) at hu
  change CasselmanWallach P.target (operators Y) at hy
  have := hx.poly
  have := hu.poly
  have := hy.poly
  have := Moment.separating (X := X.V)
  have := Moment.separating (X := U.V)
  have := Moment.separating (X := Y.V)
  obtain ⟨D⟩ := P.bilateral_degrees
  exact D.flip.target_iso (strict_projections P.source) hy sy hx sx hu su
    ((pairedSlices hx hy hf).flip_nonzero (paired_nonzero hx hy hf hn))
    ((pairedSlices hu hy hg).flip_nonzero (paired_nonzero hu hy hg hm))

theorem paired_multiplicity (hx : CasselmanWallach P.source (operators X)) (sx : X.Simple)
    (hy : CasselmanWallach P.target (operators Y)) (sy : Y.Simple) :
    P.howePair.W.AtMostOne (tensor Y X) := by
  intro f g hf hg hn
  have := hy.poly
  have := Moment.separating (X := Y.V)
  obtain ⟨D⟩ := P.bilateral_degrees
  obtain ⟨c,he⟩ := D.multiplicity hx sx hy sy (pairedSlices hx hy hf) (pairedSlices hx hy hg)
    (paired_nonzero hx hy hf hn)
  exact ⟨c,paired_multiple hx hy hf hg he⟩

theorem paired_howe : P.howePair.PairedHowe where
  target := P.paired_target
  source := P.paired_source
  multiplicity := P.paired_multiplicity

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
