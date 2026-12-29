import CombUnipotent.AC.ReesClosedLimit
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Reading the scalar fibre in a second operator algebra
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
theorem projection_points (x : B →ₐ[k] k) (y : B[X] →ₐ[k] k)
    (hy : ∀ p, y p = x (p.eval 0)) :
    x ∈ points ι Y ↔ y ∈ points ν (ModuleCat.of S (L ⧸ t.range)) := by
  apply not_congr
  constructor
  · intro h z
    obtain ⟨l,rfl⟩ := t.range.mkQ_surjective z
    obtain ⟨r,⟨b,hb,rfl⟩,hr⟩ := h (q l)
    refine ⟨ν (C b),⟨C b,by rw [hy,eval_C,hb],rfl⟩,?_⟩
    change ν (C b) • t.range.mkQ l = 0
    rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,← hk,he,eval_C]
    exact hr
  · intro h z
    obtain ⟨l,rfl⟩ := hq z
    obtain ⟨r,⟨p,hp,rfl⟩,hr⟩ := h (t.range.mkQ l)
    refine ⟨ι (p.eval 0),⟨_,(hy p).symm.trans hp,rfl⟩,?_⟩
    rw [← he,hk,← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_smul]
    exact hr

end BMSZ.AC.Rees
