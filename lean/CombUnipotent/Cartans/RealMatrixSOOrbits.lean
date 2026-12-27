import CombUnipotent.Cartans.RealMatrixSOUnsplit

/-! # Exactly two special orthogonal classes for each nonzero pure complex Cartan -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K N : Subgroup (V ≃ₗ[ℂ] V)} {f g : V ≃ₗ[ℂ] V}

variable {p q : ℕ}

/-- Exactly two special orthogonal orbits in a single real orthogonal class. -/
def Splits (C : ClassicalSpace V) (x : CartanD.Shape p q) :=
  ∃ H K, TypeD H C x ∧ TypeD K C x ∧ ¬Special C H K ∧
    ∀ N, TypeD N C x → Special C H N ∨ Special C K N

variable [FiniteDimensional ℂ V]

theorem TypeD.test {x : CartanD.Shape p q} (h : TypeD H C x) (hg : Sends C g H K) :
    Special C H K ↔ LinearMap.det g.toLinearMap = 1 ∨ 0 < x.s + x.r + x.split := by
  rw [hg.special,h.reversing]

theorem TypeD.two {x : CartanD.Shape p q} (h : TypeD H C x)
    (he : C.ε = 1) (hd : C.d = 1) (hn : 0 < finrank ℂ V) (hp : x.s+x.r+x.split = 0) :
    ∃ g : C.realGroup, g.val ∈ C.compactGroup ∧ g*g = 1 ∧ LinearMap.det g.val.toLinearMap = -1 ∧
      TypeD (moved g.val H) C x ∧ ¬Special C H (moved g.val H) ∧
      ∀ N, TypeD N C x → Special C H N ∨ Special C (moved g.val H) N := by
  obtain ⟨g,hg,hg',hm⟩ := C.real_reflection he hd hn
  let z := to_moved g.property H
  refine ⟨g,hg,hg',hm,h.move hg,?_,fun _ hk ↦ z.two hm ((h.orth hk).mpr rfl)⟩
  rw [h.test z,hm,hp]
  norm_num

theorem split_iff (x : CartanD.Shape p q) (he : C.ε = 1) (hd : C.d = 1)
    (hs : C.gradingSignature = (p,q)) :
    Splits C x ↔ 0 < x.pairs ∧ x.s+x.r+x.split = 0 := by
  have hx := x.pos
  have hy := x.neg
  constructor
  · rintro ⟨H,K,h,k,hk,_⟩
    by_contra hn
    exact hk ((h.single k hs (by omega)).mpr rfl)
  · rintro ⟨hn,hp⟩
    obtain ⟨H,_,h⟩ := TypeD.exists_in he hd hs x
    have hdim : 0 < finrank ℂ V := by
      rw [← C.gradingSignature_sum,hs]
      dsimp
      omega
    obtain ⟨g,_,_,_,k,hk,hz⟩ := h.two he hd hdim hp
    exact ⟨H,moved g.val H,h,k,hk,hz⟩

theorem split_signature {x : CartanD.Shape p q} (he : C.ε = 1) (hd : C.d = 1)
    (hs : C.gradingSignature = (p,q)) (h : Splits C x) :
    0 < x.pairs ∧ p = 2*x.pairs ∧ q = 2*x.pairs := by
  obtain ⟨hn,hz⟩ := (split_iff x he hd hs).mp h
  have hx := x.pos
  have hy := x.neg
  omega

end BMSZ.Counting.RealMatrix.Regular
