import CombUnipotent.AC.ReesProjectionPoints

/-! # The special locus of a prescribed family in the slice and scalar coordinates
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit Polynomial
open scoped Classical

variable {k B R S : Type} [Field k] [CommRing B] [Algebra k B]
    [Ring R] [Algebra k R] [Ring S] [Algebra k S]
    (ι : B →ₐ[k] R) (Y : ModuleCat.{0} R)
    (ν : B[X] →ₐ[k] S) (L : ModuleCat.{0} S)
    (t : End S L) (q : L →+ Y) (hq : Function.Surjective q)
    (hk : ∀ l, q l = 0 ↔ l ∈ t.range)
    (he : ∀ (p : B[X]) l, q (ν p • l) = ι (p.eval 0) • q l)

include hq hk he in
theorem scalar_locus [IsAlgClosed k] [Algebra.FiniteType k B]
    (ht : ∀ l, t l = ν X • l) (hi : Function.Injective t)
    (hf : finiteOver ν L) (x : B →ₐ[k] k) (y : B[X] →ₐ[k] k)
    (hy : ∀ p, y p = x (p.eval 0)) :
    x ∈ points ι Y ↔
      equations {z ∈ points ν L | z X ≠ 0} ≤ RingHom.ker y.toRingHom := by
  rw [projection_points ι Y ν L t q hq hk he x y hy,closed_limit ν L X t ht hi hf]
  exact and_iff_left (by rw [hy,eval_X,map_zero])

end BMSZ.AC.Rees
