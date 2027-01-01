import CombUnipotent.CountingProof.HeckeAction

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance LaurentPolynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Transport of reflections. -/
theorem transport_reflection (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) {t : W} (ht : cs.IsReflection t) :
    cs'.IsReflection (e t) := by
  rcases ht with ⟨w, i, rfl⟩
  refine ⟨e w, f i, ?_⟩
  simp only [map_mul, map_inv, hs]

end BMSZ.Counting.Hecke
