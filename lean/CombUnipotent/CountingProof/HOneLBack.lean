import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple
import CombUnipotent.CountingProof.HOneLCell
import CombUnipotent.CountingProof.HOneLSurj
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

/-- Every reversed witness comes from occurrences on the source side. -/
theorem signed_label_backward [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (S : Resolution W L) (T : Resolution W' L') {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i j : L) (h : ConstituentOrder (simpleBasis cs' hb') (T.action (twistLabel e (lengthCharacter cs) S T j)) (T.action (twistLabel e (lengthCharacter cs) S T i))) : ConstituentOrder (simpleBasis cs hb) (S.action i) (S.action j) := by
  unfold ConstituentOrder at h ⊢
  rcases h with ⟨o, o', h1, h2, h3⟩
  obtain ⟨y, hy⟩ := longest_transport_surjective e b o
  obtain ⟨x, hx⟩ := longest_transport_surjective e b o'
  subst o
  subst o'
  simp only [signed_label_cellMultiplicity (cs := cs) (cs' := cs') e f hs S T hb hb' y j,
    signed_label_cellMultiplicity (cs := cs) (cs' := cs') e f hs S T hb hb' x i] at h1 h2
  refine ⟨x, y, ?_, ?_, ?_⟩
  · assumption
  · assumption
  · exact (transport_longest_both (cs := cs) (cs' := cs') e f hs hb hb' x y).mpr h3

end BMSZ.Counting.Hecke
