import CombUnipotent.Analysis.VacuumCartan

/-!
# The vacuum phase for a balanced quaternionic pair

The Cartan involution is inner on these groups. In the notation of
Lemma 4.1 it is conjugation by L. The argument does not require choosing
a preferred lift of a dilation or fixing the signs of individual weights.
-/

noncomputable section
namespace BMSZ.Analysis.Vacuum

variable {G : Type*} [Group G] {a : G → ℂ}

/-- The coefficient of a unit vector fixed by the compact subgroup.
For g = k exp X k', take b(t) = exp(tX). -/
structure Spherical (a : G → ℂ) where
  K : Subgroup G
  L : K
  normalized : a 1 = 1
  adjoint : ∀ g, a g⁻¹ = star (a g)
  compact : ∀ (k k' : K) g, a ((k : G) * g * k') = a g
  cartan : ∀ g, ∃ (k k' : K) (b : ℝ → G), g = (k : G) * b 1 * k' ∧ b 0 = 1 ∧
    (L : G) * b 1 * (L : G)⁻¹ = (b 1)⁻¹ ∧ Continuous (fun t ↦ a (b t))

namespace Spherical

variable (S : Spherical a)
include S

theorem real (g : G) : ((a g).re : ℂ) = a g := by
  apply Complex.conj_eq_iff_re.mp
  change star (a g) = a g
  obtain ⟨k,k',b,rfl,_,hi,_⟩ := S.cartan g
  rw [← S.adjoint,mul_inv_rev,mul_inv_rev,← mul_assoc,S.compact]
  have h : a ((k' : G)⁻¹ * (b 1)⁻¹ * (k : G)⁻¹) = a ((b 1)⁻¹) :=
    S.compact k'⁻¹ k⁻¹ _
  rw [h,← hi]
  exact S.compact S.L S.L⁻¹ _

theorem positive (hn : ∀ g, a g ≠ 0) (g : G) : 0 < (a g).re := by
  obtain ⟨k,k',b,rfl,hb,_,hc⟩ := S.cartan g
  rw [S.compact]
  by_contra! h
  have he : 0 ≤ (a (b 0)).re := by simp [hb,S.normalized]
  obtain ⟨t,ht⟩ := intermediate_value_univ 1 0 (Complex.continuous_re.comp hc)
    (show 0 ∈ Set.Icc (a (b 1)).re (a (b 0)).re from ⟨h,he⟩)
  change (a (b t)).re = 0 at ht
  exact hn (b t) ((S.real _).symm.trans (by rw [ht,Complex.ofReal_zero]))

theorem norm_eq (hn : ∀ g, a g ≠ 0) (g : G) : (‖a g‖ : ℂ) = a g := by
  rw [← S.real g,Complex.norm_real,Real.norm_of_nonneg (S.positive hn g).le]

/-- Arbitrary unit phases from a Schrödinger normal form disappear from
the normalized vacuum coefficient itself. -/
theorem cartanValue {c z z' n m : ℕ} {t : G → Coord n} {r : G → Coord m}
    (h : ∀ g, ∃ ζ, ‖ζ‖ = 1 ∧ CartanValue c z z' (t g) (r g) ζ (a g)) (g : G) :
    CartanValue c z z' (t g) (r g) 1 (a g) := by
  have habs (x : G) : ‖a x‖ = coefficient c z z' (t x) (r x) := by
    obtain ⟨_,hζ,hx⟩ := h x
    exact hx.abs hζ
  have hn (x : G) : a x ≠ 0 :=
    norm_pos_iff.mp ((coefficient_pos ..).trans_eq (habs x).symm)
  have he : (coefficient c z z' (t g) (r g) : ℂ) = a g := by
    rw [← habs g,S.norm_eq hn]
  obtain ⟨ζ,_,hg⟩ := h g
  have hz : ζ = 1 := by
    apply mul_right_cancel₀ (show (coefficient c z z' (t g) (r g) : ℂ) ≠ 0 from
      Complex.ofReal_ne_zero.mpr (coefficient_pos ..).ne')
    rw [one_mul,← hg.eval,he]
  exact hz ▸ hg

end Spherical

/-- Given a normal form with arbitrary unit phase, the positive modulus has
the same spectra and a normal form with trivial phase. -/
theorem CartanValue.modulus {c z z' n m : ℕ} {t : Coord n} {r : Coord m} {ζ v : ℂ}
    (h : CartanValue c z z' t r ζ v) (hz : ‖ζ‖ = 1) :
    CartanValue c z z' t r 1 (‖v‖ : ℂ) := by
  rw [h.abs hz]
  obtain ⟨a,b,l,w,_,_,_,⟨s⟩,⟨s'⟩,⟨hs⟩,_,_⟩ := h
  refine ⟨a,b,l,w,1,1,1,⟨s⟩,⟨s'⟩,⟨hs⟩,by simp,?_⟩
  simp only [one_smul,gaussian_spectrum hs s s'.dual,one_mul]

/-- The two factors of the ambient vacuum may initially have unrelated phases.
Sphericity of their product suffices. -/
theorem Spherical.cartanPair (S : Spherical a) {t r : G → Coord 1}
    (h : ∀ g, ∃ ζ ξ v w, ‖ζ‖ = 1 ∧ ‖ξ‖ = 1 ∧
      CartanValue 2 0 0 (t g) (r g) ζ v ∧
      CartanValue 2 0 0 (t g) (0 : Coord 1) ξ w ∧ a g = v*w)
    (g : G) : ∃ v w, CartanValue 2 0 0 (t g) (r g) 1 v ∧
      CartanValue 2 0 0 (t g) (0 : Coord 1) 1 w ∧ a g = v*w := by
  have hn (x : G) : a x ≠ 0 := by
    obtain ⟨_,_,_,_,hz,hi,hv,hw,he⟩ := h x
    apply norm_pos_iff.mp
    rw [he,norm_mul,hv.abs hz,hw.abs hi]
    exact mul_pos (coefficient_pos ..) (coefficient_pos ..)
  obtain ⟨_,_,v,w,hz,hi,hv,hw,he⟩ := h g
  refine ⟨_,_,hv.modulus hz,hw.modulus hi,?_⟩
  rw [← Complex.ofReal_mul,← norm_mul,← he,S.norm_eq hn]

end BMSZ.Analysis.Vacuum
