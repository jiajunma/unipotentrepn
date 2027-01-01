import CombUnipotent.CountingProof.HeckeAcross
import CombUnipotent.Specht.BiSimple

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

/-- The identified longest translation covers every target index. -/
theorem longest_transport_surjective (e : W ≃* W') (b : W) : Function.Surjective (fun i : W => e (b * i)) := by
  intro j
  refine ⟨b⁻¹ * e.symm j, ?_⟩
  simp

end BMSZ.Counting.Hecke
