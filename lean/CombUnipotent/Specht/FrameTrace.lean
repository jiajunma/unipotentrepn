import CombUnipotent.Specht.FrameIso

/-! # Comparison of the ordered and paired characters -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired
variable {I V W : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Perm I) V)
  (σ : Representation ℂ (Perm I) W)

theorem symmetric_inverse (p : Perm I) : ρ.character p⁻¹ = ρ.character p := by
  obtain ⟨h,he⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv p).symm)
  rw [← he,char_conj]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem fiber_trace (x : Perm I × Perm I) :
    (fiber ρ σ).character x = σ.character x.1 * ρ.character x.2 := by
  rw [fiber,char_linHom]
  change ρ.character x.2⁻¹ * _ = _
  rw [symmetric_inverse,mul_comm]
  rfl

theorem bi_same_char {J K : Type} [Fintype J] [Fintype K] (e : I ⊕ J ≃ K)
    (s : Representation ℂ (Perm I × Perm J) V) (t : Representation ℂ (Perm I × Perm J) W)
    (h : s.character = t.character) : (bi e s).character = (bi e t).character := by
  let := Fintype.ofFinite (SignedPerm K)
  let := Fintype.ofFinite (SignedPerm I × SignedPerm J)
  funext g
  simp only [bi,coind_char,promote_char,h]

def frameRep : FDRep ℂ (SignedPerm (Doubled I)) := FDRep.of (action ρ σ)

abbrev frames : Representation ℂ (SignedPerm (Doubled I)) (frameRep ρ σ).V := (frameRep ρ σ).ρ

theorem frames_trace : (frames ρ σ).character = (bi (half I) (fiber ρ σ)).character :=
  char_iso (frameIso ρ σ)

variable {n : ℕ} (e : Fin n ⊕ Fin n ≃ Doubled (Fin n)) (p q : Nat.Partition n)

theorem frame_character :
    (label e p q).character = (frames (young q) (young p)).character := by
  refine (change_character e (half _) (pairYoung p q)).trans ?_
  rw [frames_trace]
  apply bi_same_char
  funext x
  rw [pair_trace,fiber_trace]

theorem mult_same_char {G L : Type} [Group G] [Group L] [Finite L]
    (φ : L →* G) (ψ : L →* ℂ)
    (s : Representation ℂ G V) (t : Representation ℂ G W)
    (h : s.character = t.character) : inducedMultiplicity φ ψ s = inducedMultiplicity φ ψ t := by
  apply Nat.cast_injective (R := ℂ)
  rw [mean_mult,mean_mult,h]

theorem eta_balanced :
    inducedMultiplicity (H (Fin n)).subtype eta (label e p q) = if p = q then 1 else 0 := by
  rw [mult_same_char _ _ _ _ (frame_character e p q)]
  exact (eta_full (young q) (young p)).trans ((young_hom q p).trans (by simp only [eq_comm (a := q)]))

end BMSZ.Counting.Wreath
