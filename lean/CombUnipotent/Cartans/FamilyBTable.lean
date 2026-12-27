import CombUnipotent.Cartans.FamilyBLines

/-! # Odd orthogonal orbit representatives for the two good signature lists -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open Cartans Orbit Symbols Continuation
open scoped Classical

variable {xs : DualPart} {p q : ℕ} {H : Type} [Group H]
  (h : DualOrbit xs (root .B)) (i : Branch) (D : H ≃* integralPair xs .B)
  (e : ∀ x : Cartan p q, Coordinates xs ≃ x.axes)

theorem model_eq (k : SourceIndex .B (p,q)) :
    modelRow h i (p,q) k =
      pairRows (rowOf (Bpart xs .B) (badSource .B k.1) (inducing_inj _ _ k.1))
        (rowOf (Gpart xs .B) (bSource (GoodTerm.sizes k.2)) (bSource_inj _)) := by
  obtain ⟨b,z⟩ := k
  cases z <;> rfl

variable (hz : Form xs .B (p,q)) (hf : Fits xs .B (p,q))

theorem alignment (a : AllOrbits e) :
    Aligned D ((orbitTable h D e).row a)
      (modelRow h i (reduced xs .B (p,q)) (crossList h hz hf i e a).val) := by
  let k := crossList h hz hf i e a
  have hn := residual_rank h hz hf
  have hsizes := entry_sizes h e a.1 (rep a) hz hf i
  rw [rep_orbit] at hsizes
  obtain ⟨ht,hu,hc,hd,hl,hs,hr⟩ := hsizes
  have hb := (rank_bad_part h).trans ((live h i hn k.val).mp k.property).symm
  have hg := (GoodTerm.rank k.val.2 hn).symm
  erw [model_eq h i k.val]
  refine aligned_pair (c := Bpart xs .B) (d := Gpart xs .B) (S := badSource .B k.val.1)
    (T := bSource k.goodSizes) ((orbitTable h D e).row a) D
    (hi := inducing_inj _ _ k.val.1) (hj := bSource_inj k.goodSizes)
    hb hg (Frame.transport (k.badLetters hn) (k.goodLetters hn)) (fun _ ↦ rfl) ?_
  exact Frame.compare_lines (rep a)
    (s' := k.goodSizes.2.1.1) (r' := k.goodSizes.2.1.2)
    (t := k.badSizes.1) (u := k.goodSizes.1)
    (c := k.badSizes.2.2.1) (d := k.badSizes.2.2.2) (l := k.goodSizes.2.2)
    (k.badLetters hn) (k.goodLetters hn) ht hu hc hd hl hs hr

def family (hz : Form xs .B (p,q)) (hf : Fits xs .B (p,q)) :
    Family D (orbitTable h D e).row (modelRow h i (reduced xs .B (p,q))) := by
  refine Family.active (crossList h hz hf i e) (alignment h i D e hz hf) ?_
  intro k hk
  cases he : modelRow h i (reduced xs .B (p,q)) k with
  | none => rfl
  | some x => exact (hk (by erw [he]; rfl)).elim

include hz in
theorem table_parameters : (orbitTable h D e).Parameters D h i (p,q) := by
  by_cases hf : Fits xs .B (p,q)
  · rw [OrbitTable.Parameters,ite_eq_left hf]
    let F := family h i D e hz hf
    exact ⟨F.place,F.matching⟩
  · rw [OrbitTable.Parameters,ite_eq_right hf]
    exact excluded h e hf

include hz in
theorem representatives : (orbitTable h D e).Representatives D h i (p,q) :=
  (table_parameters h i D e hz).representatives

end BMSZ.Counting.CartanB
