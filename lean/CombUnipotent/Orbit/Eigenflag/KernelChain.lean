import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.RingTheory.Ideal.Maps

/-! # The chain of kernels of a surjective algebra endomorphism -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

/-- Surjective endomorphisms of a Noetherian ring are injective.
The endomorphism need only be linear over the ground field. -/
theorem noetherian_inverse [IsNoetherianRing A] (u : A →ₐ[K] A)
    (h : Function.Surjective u) : Function.Injective u := by
  let F (n : ℕ) := RingHom.ker (u^n).toRingHom
  have hm : Monotone F := by
    apply monotone_nat_of_le_succ
    intro n a ha
    change (u^n) a = 0 at ha
    change (u^(n+1)) a = 0
    rw [pow_succ',AlgHom.mul_apply,ha,map_zero]
  have hs (n : ℕ) : Function.Surjective (u^n) := by
    induction n with
    | zero => exact Function.surjective_id
    | succ n ih => rw [pow_succ']; exact h.comp ih
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨F,hm⟩
  intro a b e
  obtain ⟨c,hc⟩ := hs n (a-b)
  have hc' : c ∈ F (n+1) := by
    change (u^(n+1)) c = 0
    rw [pow_succ',AlgHom.mul_apply,hc,map_sub,e,sub_self]
  have hk : F n = F (n+1) := hn _ n.le_succ
  rw [← hk] at hc'
  change (u^n) c = 0 at hc'
  exact sub_eq_zero.mp (hc.symm.trans hc')

end BMSZ.Orbit.Eigenflag
