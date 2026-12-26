import CombUnipotent.CountingProof.Dominance

/-! # Weyl conjugacy for the infinitesimal characters and Lemma 6.6 -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

open Dynkin Sum

def Sends (g : SignedPerm I) (x x' : I → ℤ) : Prop :=
  ∀ i, (x' (g.π i) : ℂ) = g.ε i * x i

variable {g h : SignedPerm I} {x x' x'' : I → ℤ} {y y' : J → ℤ} {p q : ℕ}

theorem Sends.mul (hh : Sends h x' x'') (hg : Sends g x x') : Sends (h*g) x x'' := by
  intro i
  simp only [mul_perm,Perm.mul_apply,hh _,hg _,mul_sign,mul_assoc]

theorem Sends.inv (hg : Sends g x x') : Sends g⁻¹ x' x := by
  intro i
  obtain ⟨j,rfl⟩ := g.π.surjective i
  simp [hg j,← mul_assoc,g.sq]

theorem Sends.abs (hg : Sends g x x') (i : I) :
    (x' (g.π i)).natAbs = (x i).natAbs := by
  have he := hg i
  apply Int.natAbs_eq_natAbs_iff.mpr
  rcases g.signs i with h|h
  · left
    rw [h,one_mul] at he
    exact_mod_cast he
  · right
    rw [h,neg_one_mul] at he
    exact_mod_cast he

theorem Sends.coset (hg : Sends g x x') (hx : Coset p x) : Coset p x' := by
  intro i
  obtain ⟨j,rfl⟩ := g.π.surjective i
  have := hg.abs j
  have := hx j
  omega

theorem Sends.blocks {k : SignedPerm J} (hg : Sends g x x') (hk : Sends k y y') :
    Sends (Roots.blocks (g,k)) (Sum.elim x y) (Sum.elim x' y') := by
  rintro (i|j)
  · exact hg i
  · exact hk j

variable [Fintype I] [Fintype J] {t : Dynkin}

def Conjugate (t : Dynkin) (x x' : I → ℤ) : Prop := ∃ g ∈ weyl I t, Sends g x x'

theorem Conjugate.refl (t : Dynkin) (x : I → ℤ) : Conjugate t x x :=
  ⟨1,(weyl _ _).one_mem,fun _ ↦ by simp⟩

theorem Conjugate.symm (h : Conjugate t x x') : Conjugate t x' x :=
  let ⟨_,h₁,h₂⟩ := h
  ⟨_,(weyl _ _).inv_mem h₁,h₂.inv⟩

theorem Conjugate.trans (h : Conjugate t x x') (h' : Conjugate t x' x'') : Conjugate t x x'' :=
  let ⟨_,h₁,h₂⟩ := h
  let ⟨_,h₃,h₄⟩ := h'
  ⟨_,(weyl _ _).mul_mem h₃ h₁,h₄.mul h₂⟩

theorem Conjugate.coset (h : Conjugate t x x') : Coset p x → Coset p x' :=
  let ⟨_,_,h₂⟩ := h
  h₂.coset

/-- The only input about the initial representative is its two component
spectra. In type D both component changes of signs must have the right parity. -/
theorem lemma_6_6 (f : Family) (n : ℕ) {R : I → I → Prop} {S : J → J → Prop}
    (hx : Coset (goodBit n f) x) (hy : Coset (1-goodBit n f) y)
    (hb : Conjugate (badType f) x x') (hg : Conjugate (ambient f) y y')
    (hb' : Chamber (badType f) R x') (hg' : Chamber (goodIntegral f) S y') :
    Dominant (ambient f) (Sum.Lex R S) (Sum.elim x' y') ∧
      Conjugate (ambient f) (Sum.elim x y) (Sum.elim x' y') := by
  refine ⟨(lemma_6_6_dominant f n (hb.coset hx) (hg.coset hy)).mpr ⟨hb',hg'⟩,?_⟩
  obtain ⟨g,hm,hs⟩ := hb
  obtain ⟨h,ht,hu⟩ := hg
  exact ⟨_,((nested f hx hy).2 (blocks_mem.mpr ⟨hm,ht⟩)).1,hs.blocks hu⟩

end BMSZ.Counting.Roots
