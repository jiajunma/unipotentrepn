import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneDTranslate
import CombUnipotent.CountingProof.HOneTLongestCell

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The whole source cell maps onto the corresponding target cell. -/
theorem transport_double_image [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i : W) : (fun x => e (b * x)) '' Wall.double (Wall.lhs (doubleAction W)) (Wall.rhs (doubleAction W)) (simpleBasis cs hb) i = Wall.double (Wall.lhs (doubleAction W')) (Wall.rhs (doubleAction W')) (simpleBasis cs' hb') (e (b * i)) := by
  apply Set.ext
  intro y
  constructor
  · intro hy
    rcases hy with ⟨x, hx, hxy⟩
    have hx' := (transport_longest_double cs cs' e f hs hb hb' i x).mp hx
    change e (b * x) = y at hxy
    rw [← hxy]
    exact hx'
  · intro hy
    obtain ⟨z, hzy⟩ := e.surjective y
    refine ⟨b * z, ?_, ?_⟩
    · apply (transport_longest_double cs cs' e f hs hb hb' i (b * z)).mpr
      rw [longest_twice cs hb z]
      rw [hzy]
      exact hy
    · change e (b * (b * z)) = y
      rw [longest_twice cs hb z]
      exact hzy

end BMSZ.Counting.Hecke
