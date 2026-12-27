import CombUnipotent.Cartans.BSourceIndex

/-! # The nonempty type B entries of the integral Cartan table -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Cartans Orbit DualPart DualPart.Weyl Symbols Continuation

variable {xs : DualPart} {p q : ℕ} (h : DualOrbit xs (root .B))

include h in
theorem rank_bad_part : (Bpart xs .B).S.rank = nb xs .B := by
  have hr := left_rank h
  rw [left_eq] at hr
  exact hr.symm.trans (Bad.bad_rank h)

include h in
theorem rank_good_part :
    2 * (Gpart xs .B).S.rank + 1 = orbitDim (Counting.good xs .B) (root .B) := by
  let z := trivialSelection (Counting.good xs .B) (root .B)
  have hr := right_rank h z
  rw [← show (rightPair z).1.card + (rightPair z).2.card = _ from hr]
  exact shapes_dimension h.good z.property

include h in
theorem total_rank (hz : Form xs .B (p,q)) :
    p + q = 2 * (nb xs .B + (Gpart xs .B).S.rank) + 1 := by
  have hd := form_split h hz
  rw [← rank_good_part h] at hd
  dsimp at hd
  omega

include h in
theorem residual_rank (hz : Form xs .B (p,q)) (hf : Fits xs .B (p,q)) :
    (p - nb xs .B) + (q - nb xs .B) = 2 * (Gpart xs .B).S.rank + 1 := by
  have hd := total_rank h hz
  obtain ⟨hp,hq⟩ := hf
  dsimp at hp hq
  omega

variable (i : Branch) (hn : p+q = 2 * (Gpart xs .B).S.rank + 1)

include hn in
theorem live (k : SourceIndex .B (p,q)) :
    (modelRow h i (p,q) k).isSome ↔ (badSource .B k.1).rank = nb xs .B := by
  obtain ⟨b,z⟩ := k
  have hg := (GoodTerm.rank z hn).symm
  cases z with
  | inl v | inr v =>
    change (Gpart xs .B).S.rank = (bSource v.val).rank at hg
    change (pairRows (rowOf (Bpart xs .B) (badSource .B b) (inducing_inj _ _ b))
      (rowOf (Gpart xs .B) (bSource v.val) (bSource_inj v.val))).isSome = true ↔ _
    unfold rowOf
    rw [dite_eq_left hg]
    split
    · next hb =>
      exact iff_of_true rfl (hb.symm.trans (rank_bad_part h))
    · next hb =>
      exact iff_of_false Bool.false_ne_true (fun he ↦ hb ((rank_bad_part h).trans he.symm))

include hn in
theorem list_size (k : SourceIndex .B (p,q)) :
    (IntegralTerms.list h i (p,q) k).size =
      if (badSource .B k.1).rank = nb xs .B then 1 else 0 := by
  rw [IntegralTerms.size_B]
  exact if_congr (live h i hn k) rfl rfl

abbrev Live (h : DualOrbit xs (root .B)) (i : Branch) (p q : ℕ) :=
  {k : SourceIndex .B (p,q) // (modelRow h i (p,q) k).isSome}

def liveIndices (hn : p+q = 2 * (Gpart xs .B).S.rank + 1) :
    Live h i p q ≃ BadIndex (nb xs .B) × GoodIndex p q :=
  (Equiv.subtypeEquivRight (live h i hn)).trans (listed hn)

def listParameters (hz : Form xs .B (p,q)) (hf : Fits xs .B (p,q)) :
    Parameter p q (nb xs .B) ≃ Live h i (p - nb xs .B) (q - nb xs .B) :=
  (CartanB.factors hf.1 hf.2).trans (liveIndices h i (residual_rank h hz hf)).symm

end BMSZ.Counting.CartanB
