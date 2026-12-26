import CombUnipotent.Specht.SignedCount

/-! # Two-coset induction along a kernel embedding -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

variable {H G V : Type} [Group G] [Group H]
  {φ : H →* G} {χ : G →* ℂ} {a : G}

/-- The explicit embedding, including the other coset representative.
The domain need not be defined as a subtype. -/
structure Double (φ : H →* G) (χ : G →* ℂ) (a : G) : Prop where
  inj : Function.Injective φ
  sq : ∀ g, χ g * χ g = 1
  image : ∀ g, (∃ h, φ h = g) ↔ χ g = 1
  odd : χ a = -1

namespace Double
variable (h : Double φ χ a)

def rep (a : G) (b : Bool) : G := if b then a else 1

include h in
theorem even (x : H) : χ (φ x) = 1 := (h.image _).mp ⟨x,rfl⟩

include h in
theorem separate (b c : Bool) (x y : H) (he : rep a b * φ x = rep a c * φ y) :
    b = c := by
  have hh := congrArg χ he
  rw [map_mul,map_mul,h.even,h.even,mul_one,mul_one] at hh
  cases b <;> cases c <;> first | rfl | norm_num [rep,h.odd] at hh

def coordinates (h : Double φ χ a) : Bool × H ≃ G :=
  Equiv.ofBijective (fun p ↦ rep a p.1 * φ p.2) ⟨by
    rintro ⟨b,x⟩ ⟨c,y⟩ he
    have he' : rep a b * φ x = rep a c * φ y := he
    have hb := h.separate b c x y he'
    subst c
    exact Prod.ext rfl (h.inj (mul_left_cancel he')),by
    intro g
    rcases mul_self_eq_one_iff.mp (h.sq g) with hg|hg
    · obtain ⟨x,rfl⟩ := (h.image g).mpr hg
      exact ⟨(false,x),one_mul _⟩
    · have h₁ : χ a⁻¹ = -1 := by
        have he := map_mul χ a a⁻¹
        rw [mul_inv_cancel,map_one,h.odd,neg_one_mul] at he
        exact neg_eq_iff_eq_neg.mp he.symm
      obtain ⟨x,hx⟩ := (h.image (a⁻¹*g)).mpr (by rw [map_mul,h₁,hg]; norm_num)
      exact ⟨(true,x),show a * φ x = g by rw [hx,mul_inv_cancel_left]⟩⟩

variable [Finite G] [Finite H] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ H V)

include h in
theorem expanded (g : G) :
    (coind φ ρ).character g = cosetTerm φ ρ g 1 + cosetTerm φ ρ g a := by
  rw [character_cosets _ _ (rep a) h.coordinates (fun _ _ ↦ rfl),Fintype.sum_bool,add_comm]
  rfl

include h in
theorem restricted (x y : H) (he : a * φ y = φ x * a) :
    (coind φ ρ).character (φ x) = ρ.character x + ρ.character y := by
  rw [h.expanded,term_eval _ _ h.inj _ _ x (by simp),term_eval _ _ h.inj _ _ y he]

include h in
theorem vanishes (g : G) (hg : χ g ≠ 1) : (coind φ ρ).character g = 0 := by
  have hx (u : G) (x : H) : u * φ x ≠ g * u := by
    intro he
    apply hg
    have hh := congrArg χ he
    rw [map_mul,map_mul,h.even,mul_one] at hh
    have hn : χ u ≠ 0 := left_ne_zero_of_mul_eq_one (h.sq u)
    exact mul_right_cancel₀ hn (hh.symm.trans (one_mul _).symm)
  rw [h.expanded,term_zero _ _ g 1 (hx _),term_zero _ _ g a (hx _),zero_add]

end Double

end BMSZ.Counting.Wreath
