import CombUnipotent.Howe.SourceDuality

/-!
# Every nonzero continuous paired map realizes an open quotient

Obtain one open map from the simple quotient of the full lift.
Multiplicity one puts each elementary tensor in the image of the
specified nonzero map. The Fréchet lifting argument gives openness.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic QuotientDual BMSZ.Howe
attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X : Action A.G} {Y : Action S.G}

theorem paired_quotient (a : CasselmanWallach P.source (operators X)) (sx : X.Simple)
    (b : CasselmanWallach P.target (operators Y)) (sy : Y.Simple)
    (h : P.howePair.Paired X Y) : P.howePair.W.Quotient (tensor Y X) := by
  have := a.dual_pairing.right.poly
  have q := (P.sourceLift_quotient a sx b sy).mp h
  have e : (GoodTower.diagonal a.smoothDual P.howePair.W).Coinvariants (P.sourceLift a) :=
    P.full_coinvariants (operators a.smoothDual)
  obtain ⟨j⟩ := Pair.open_joint_of_quotient (P := P.howePair) (X := a.smoothDual) e q
  obtain ⟨f,⟨he,hs,ho,_⟩,_⟩ := open_tensor a.dual_pairing j b sx
    (a.dual_pairing.simple_iff.mp sx)
  exact ⟨f,he,hs,ho⟩

theorem paired_open (a : CasselmanWallach P.source (operators X)) (sx : X.Simple)
    (b : CasselmanWallach P.target (operators Y)) (sy : Y.Simple)
    {f : P.howePair.W.V →L[ℂ] (tensor Y X).V}
    (hf : P.howePair.W.Intertwines (tensor Y X) f) (hn : ∃ w, f w ≠ 0) :
    Function.Surjective f ∧ IsOpenMap f := by
  obtain ⟨g,hg,hs,_⟩ := paired_quotient (P := P) a sx b sy ⟨a,sx,b,sy,f,hf,hn⟩
  obtain ⟨c,hc⟩ := P.paired_multiplicity a sx b sy f g hf hg hn
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have := a.poly
  have := a.count
  have := a.complete
  have := b.poly
  have := b.count
  have := b.complete
  let t : Model P.dim →L[ℂ] CompletedTensor Y.V X.V := f
  have h (y : Y.V) (x : X.V) : ∃ w, t w = pureTensor y x := by
    obtain ⟨w,hw⟩ := hs (pureTensor y x)
    exact ⟨c • w,(map_smul t c w).trans ((hc w).symm.trans hw)⟩
  exact Tensor.pure_open t h

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
