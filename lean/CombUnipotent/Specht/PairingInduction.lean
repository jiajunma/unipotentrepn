import CombUnipotent.Specht.PairingFixed

/-! # The branching formulas for the two pairing characters -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Representation
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (m : Pairing n) {ρ : Representation ℂ (Perm (Fin n)) V}
  {τ : Representation ℂ (Perm (Fin n)) W}

def epsilon : wreath m →* ℂ := signC.comp (wreath m).subtype

theorem twist_fixed (p : ρ.Equiv (signTwist τ)) (v : V) :
    v ∈ characterSpace (epsilon m) (ρ.comp (wreath m).subtype) ↔ p v ∈ fixed m τ := by
  have he (g : wreath m) : p (ρ g.val v) = signC g.val • τ g.val (p v) :=
    LinearMap.congr_fun (p.toIntertwiningMap.isIntertwining' g.val) _
  constructor
  · intro h g
    have hv : ρ g.val v = signC g.val • v := h g
    have ht := he g
    rw [hv,map_smul] at ht
    have hs := congrArg (signC g.val • ·) ht.symm
    change τ g.val (p v) = (1:ℂ) • p v
    simpa only [smul_smul,signC_mul_self,one_smul] using hs
  · intro h g
    have hv : τ g.val (p v) = (1:ℂ) • p v := h g
    change ρ g.val v = signC g.val • v
    apply p.injective
    change p _ = p _
    rw [he,hv,one_smul,map_smul]

def twistEquiv (p : ρ.Equiv (signTwist τ)) :
    characterSpace (epsilon m) (ρ.comp (wreath m).subtype) ≃ₗ[ℂ] fixed m τ where
  toFun v := ⟨p v.val,(twist_fixed m p _).mp v.prop⟩
  invFun w := ⟨p.symm w.val,(twist_fixed m p _).mpr (by rw [p.apply_symm_apply]; exact w.prop)⟩
  left_inv v := Subtype.ext (p.symm_apply_apply _)
  right_inv w := Subtype.ext (p.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add p x.val y.val)
  map_smul' c x := Subtype.ext (map_smul p c x.val)

variable {t : ℕ}

/-- The trivial character in Proposition 7.3. -/
theorem pair_trivial (m : Pairing (2*t)) (s : Tableau (2*t) P) :
    inducedMultiplicity (wreath m).subtype 1 (spechtRep s) =
      if EvenRows P then 1 else 0 := by
  rw [inducedMultiplicity_eq,← (fixedEquiv m (spechtRep s)).finrank_eq,
    ← mult_dual (action _) s,mult_eq _ s,matching_expansion]

/-- Counting (7.10). The twist is the restriction of the sign of S_(2t). -/
theorem eq_7_10 (m : Pairing (2*t)) (s : Tableau (2*t) P) :
    inducedMultiplicity (wreath m).subtype (epsilon m) (spechtRep s) =
      if ∀ j, P.colLen j % 2 = 0 then 1 else 0 := by
  obtain ⟨p⟩ := specht_sign_transpose s
  have h := pair_trivial m (transposeTableau s)
  rw [inducedMultiplicity_eq,(twistEquiv m p).finrank_eq]
  rw [inducedMultiplicity_eq] at h
  refine h.trans ?_
  have he : EvenRows P.transpose ↔ ∀ j, P.colLen j % 2 = 0 := by
    simp [EvenRows]
  by_cases hv : EvenRows P.transpose <;> simp [← he,hv]

end BMSZ.Counting.Matching
