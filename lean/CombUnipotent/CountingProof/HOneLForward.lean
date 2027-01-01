import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLCell
import CombUnipotent.CountingProof.HOneTLongestBoth

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {M : CoxeterMatrix B} {B' : Type u'} {M' : CoxeterMatrix B'}
variable {W W' : Type} [Group W] [Group W']
variable (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
variable {L L' : Type} [Fintype L] [Fintype L']
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- A pair of occurrences gives the reversed pair for the signed labels. -/
theorem signed_label_forward [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i j : L) (h : ConstituentOrder (simpleBasis cs hb) (S.action i) (S.action j)) : ConstituentOrder (simpleBasis cs' hb') (T.action (twistLabel e (lengthCharacter cs) S T j)) (T.action (twistLabel e (lengthCharacter cs) S T i)) := by
  unfold ConstituentOrder at h ⊢
  rcases h with ⟨x, y, h₁, h₂, h₃⟩
  refine ⟨e (b * y), e (b * x), ?_, ?_, ?_⟩
  · rw [signed_label_cellMultiplicity cs cs' e f hs S T hb hb' y j]
    exact h₂
  · rw [signed_label_cellMultiplicity cs cs' e f hs S T hb hb' x i]
    exact h₁
  · exact (transport_longest_both cs cs' e f hs hb hb' x y).mp h₃

end BMSZ.Counting.Hecke
