import CombUnipotent.Specht.ColorOrbit

/-! # The trivial and alternating induction identities in (8.16) tested on class functions -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  (e : I ⊕ J ≃ K) {f : SignedPerm K → ℂ}

theorem sum_stable [Fintype (SignedPerm K)] [Fintype (SignedPerm I × SignedPerm J)]
    (f : SignedPerm K → ℂ) :
    (∑ g : SignedPerm K, if Fixes (coloring e) g.π then f g * phase (coloring e) g else 0) =
    ∑ x, f (block e x) * parity x.2 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun x _ ↦ block e x) (fun x _ ↦ mem_filter.mpr
    ⟨mem_univ _,block_fixes _ _⟩) (fun _ _ _ _ he ↦ block_inj e he) ?_ ?_
  · intro g hg
    obtain ⟨x,rfl⟩ := (block_range e g).mpr (mem_filter.mp hg).2
    exact ⟨x,mem_univ _,rfl⟩
  · intro x _
    rw [phase_block]

theorem sum_colors [DecidableEq K] (hf : Central f) :
    (∑ m : Colors K (Fintype.card J), mean (fun g ↦ f g * phase m.val g)) =
    mean (fun x ↦ f (block e x) * parity x.2) := by
  let := Fintype.ofFinite (SignedPerm K)
  let := Fintype.ofFinite (SignedPerm I × SignedPerm J)
  let d := Colors K (Fintype.card J)
  have h (m : Colors K (Fintype.card J)) :
      mean (fun g ↦ f g * phase m.val g) = mean (fun g ↦ f g * phase (coloring e) g) := by
    convert orbit_mean hf (coloring e) (move e m) using 1
    rw [moved]
  have he : Nonempty d := ⟨⟨coloring e,weight_coloring e⟩⟩
  have hn : (Nat.card (Colors K (Fintype.card J)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := d)).ne'
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,stabilize hf,mean_eq,
    sum_stable,mean_eq,orbit_card e,Nat.cast_mul,mul_inv_rev]
  field_simp

variable {n : ℕ}

def cutSize (m : Fin n → Bool) : Fin (n+1) :=
  ⟨weight m,Nat.lt_succ_of_le ((Fintype.card_subtype_le (fun x ↦ m x = true)).trans
    (Fintype.card_fin n).le)⟩

def cuts (r : Fin (n+1)) : Fin (n-r.val) ⊕ Fin r.val ≃ Fin n :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.sub_add_cancel (by omega)])

def fiberColors (r : Fin (n+1)) :
    {m : Fin n → Bool // cutSize m = r} ≃ Colors (Fin n) (Fintype.card (Fin r.val)) :=
  Equiv.subtypeEquivRight (fun m ↦ by rw [Fintype.card_fin,Fin.ext_iff]; rfl)

/-- No multiplicity occurs at the middle cut or at an empty block. -/
theorem permute_mean {u : SignedPerm (Fin n) → ℂ} (hu : Central u) :
    mean (fun p ↦ u (permute p)) =
    ∑ r : Fin (n+1), mean (fun x ↦ u (block (cuts r) x) * parity x.2) := by
  rw [fourier,← Fintype.sum_fiberwise (cutSize (n := n))]
  refine sum_congr rfl (fun r _ ↦ ?_)
  rw [← sum_colors _ hu]
  refine Fintype.sum_equiv (fiberColors r) _ _ ?_
  intro m; rfl

end BMSZ.Counting.Wreath
