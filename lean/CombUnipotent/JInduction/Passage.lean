import CombUnipotent.JInduction.First

/-! # Restriction through a simple constituent and uniqueness at multiplicity one -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

variable {G H : Type} [Group G] [Group H]
  {U V W X : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]

def restrictMap (φ : G →* H) {B : Representation ℂ H V} {C : Representation ℂ H W}
    (F : B.IntertwiningMap C) : IntertwiningMap (B.comp φ) (C.comp φ) where
  toLinearMap := F.toLinearMap
  isIntertwining' g := F.isIntertwining' (φ g)

variable (φ : G →* H) (A : Representation ℂ G U)
  {B : Representation ℂ H V} {C : Representation ℂ H W} {D : Representation ℂ H X}

def post (F : B.IntertwiningMap C) :
    A.IntertwiningMap (B.comp φ) →ₗ[ℂ] A.IntertwiningMap (C.comp φ) where
  toFun f := (restrictMap φ F).comp f
  map_add' f g := IntertwiningMap.ext (LinearMap.ext fun x ↦ map_add F (f x) (g x))
  map_smul' c f := IntertwiningMap.ext (LinearMap.ext fun x ↦ map_smul F c (f x))

theorem post_inj (F : B.IntertwiningMap C) (hi : Function.Injective F) :
    Function.Injective (post φ A F) := by
  intro f g he
  exact IntertwiningMap.ext (LinearMap.ext fun x ↦ hi
    (congrArg (fun u : A.IntertwiningMap (C.comp φ) ↦ u x) he))

/-- A left inverse in the category of representations, by Maschke. -/
theorem retract [Finite H] (F : B.IntertwiningMap C) (hi : Function.Injective F) :
    ∃ R : C.IntertwiningMap B, ∀ x, R (F x) = x := by
  let := Fintype.ofFinite H
  have hn : NeZero (Nat.card H : ℂ) := ⟨complex_card_ne_zero H⟩
  let M := IntertwiningMap.equivLinearMapAsModule B C F
  have hk : M.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  obtain ⟨r,hr⟩ := MonoidAlgebra.exists_leftInverse_of_injective M hk
  exact ⟨(IntertwiningMap.equivLinearMapAsModule C B).symm r, fun x ↦ LinearMap.congr_fun hr x⟩

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [FiniteDimensional ℂ X]

theorem through (hB : B.IsIrreducible) (hc : 0 < finrank ℂ (B.IntertwiningMap C)) :
    finrank ℂ (A.IntertwiningMap (B.comp φ)) ≤ finrank ℂ (A.IntertwiningMap (C.comp φ)) := by
  have := finrank_pos_iff.mp hc
  obtain ⟨F,hF⟩ := exists_ne (0 : B.IntertwiningMap C)
  exact LinearMap.finrank_le_finrank_of_injective
    (post_inj φ A F ((IsIrreducible.injective_or_eq_zero F).resolve_right hF))

/-- Two simple representations through which a common one-dimensional
intertwining space factors are necessarily isomorphic. -/
theorem unique_path [Finite H] (hB : B.IsIrreducible) (hD : D.IsIrreducible)
    (h : finrank ℂ (A.IntertwiningMap (C.comp φ)) = 1)
    (hb : 0 < finrank ℂ (A.IntertwiningMap (B.comp φ)))
    (hd : 0 < finrank ℂ (A.IntertwiningMap (D.comp φ)))
    (hbc : 0 < finrank ℂ (B.IntertwiningMap C)) (hdc : 0 < finrank ℂ (D.IntertwiningMap C)) :
    Nonempty (B.Equiv D) := by
  have := finrank_pos_iff.mp hb
  have := finrank_pos_iff.mp hd
  have := finrank_pos_iff.mp hbc
  have := finrank_pos_iff.mp hdc
  obtain ⟨f,hf⟩ := exists_ne (0 : A.IntertwiningMap (B.comp φ))
  obtain ⟨g,hg⟩ := exists_ne (0 : A.IntertwiningMap (D.comp φ))
  obtain ⟨F,hF⟩ := exists_ne (0 : B.IntertwiningMap C)
  obtain ⟨L,hL⟩ := exists_ne (0 : D.IntertwiningMap C)
  have hi := (IsIrreducible.injective_or_eq_zero F).resolve_right hF
  obtain ⟨R,hR⟩ := retract L ((IsIrreducible.injective_or_eq_zero L).resolve_right hL)
  have hn : post φ A F f ≠ 0 := fun he ↦ hf (post_inj φ A F hi (he.trans (map_zero _).symm))
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hn).mp h (post φ A L g)
  have hne : R.comp F ≠ 0 := by
    intro hz
    apply hg
    refine IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)
    have hh : c • F (f x) = L (g x) :=
      congrArg (fun u : A.IntertwiningMap (C.comp φ) ↦ u x) hc
    have hx : R (F (f x)) = 0 := congrArg (fun u : B.IntertwiningMap D ↦ u (f x)) hz
    change g x = 0
    rw [← hR (g x), ← hh, map_smul, hx, smul_zero]
  exact ⟨(R.comp F).ofBijective ((IsIrreducible.bijective_or_eq_zero _).resolve_right hne)⟩

end BMSZ.Counting.JInduction
