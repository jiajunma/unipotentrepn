import CombUnipotent.CountingProof.HeckeRightType
import CombUnipotent.CountingProof.HOneTSymm
import CombUnipotent.CountingProof.HOneTPath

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

/-- Transport a path back along the inverse identification. -/
theorem transport_path_back [Fintype W] [Fintype W'] (e : W ≃* W') (f : B ≃ B') (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {b : W} (hb : cs.IsLongest b) (hb' : cs'.IsLongest (e b)) (i j : W) (h : Wall.reach (doubleAction W') (simpleBasis cs' hb') (e i) (e j)) : Wall.reach (doubleAction W) (simpleBasis cs hb) i j := by
  have hs' : ∀ j, e.symm (cs'.simple j) = cs.simple (f.symm j) :=
    transport_symm_simple cs cs' e f hs
  have hb₀ : cs.IsLongest (e.symm (e b)) := by
    simpa using hb
  have h' := transport_path cs' cs e.symm f.symm hs' hb' hb₀ (e i) (e j) h
  simpa using h'

end BMSZ.Counting.Hecke
