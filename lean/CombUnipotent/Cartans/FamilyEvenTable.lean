import CombUnipotent.Cartans.FamilyEvenLines

/-! # Even orthogonal representatives after taking the orientation subgroup -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp Cartans Orbit Symbols Continuation
open scoped Classical

variable {xs : DualPart} {p q : ℕ} {w : Signs} {H : Type} [Group H]
  (h : DualOrbit xs (root .D)) (i : Branch) (D : H ≃* integralPair xs .D)
  (e : OrdersD xs p q)

theorem empty (k : SourceIndex .D w) (hb : (badSource .D k.1).rank ≠ rankB xs .D) :
    modelRow h i w k = none :=
  empty_bad (c := Bpart xs .D) (d := Gpart xs .D) (S := badSource .D k.1)
    (T := datum .D k.2.val) (inducing_inj _ _ k.1) (inducing_inj _ _ k.2.val) hb

theorem alignment (a : All e) :
    Aligned D ((enlarged D e).row a)
      (modelRow h i (p-rankB xs .D,q-rankB xs .D) (row (read a))) := by
  rw [← rep_entry]
  let z := (rep a).entry a.1
  have hb := ((bad_rank z.u z.l).trans z.bad).symm
  have hg := ((good_rank z.t z.s z.r z.c z.d).trans z.good).symm
  let f : AxisB xs .D ≃ CBad z.u z.l := Fintype.equivOfCardEq hb
  let g : AxisG xs .D ≃ DGood z.t z.s z.r z.c z.d := Fintype.equivOfCardEq hg
  refine aligned_pair (c := Bpart xs .D) (d := Gpart xs .D) (S := BadD z.u z.l)
    (T := GoodD z.t z.s z.r z.c z.d) ((enlarged D e).row a) D
    (hi := inducing_inj .absent (.across true) (z.u,(),z.l))
    (hj := inducing_inj (.same false) (.same false) (z.t,(z.s,z.r),(z.c,z.d)))
    hb hg (Frame.transport f g) (fun _ ↦ rfl) ?_
  exact compare_lines (rep a) _ (orderedD z.t z.u z.c z.d z.l a.1.s a.1.r) f g
    rfl rfl rfl rfl rfl

def family (hz : Form xs .D (p,q)) (hf : Fits xs .D (p,q)) :
    Family D (enlarged D e).row (modelRow h i (p-rankB xs .D,q-rankB xs .D)) := by
  have hw : rankB xs .D ≤ p ∧ rankB xs .D ≤ q := by rw [rankB_eq h]; exact hf
  exact Family.active ((allOrbits e).trans (indices (total h hz rfl) hw))
    (alignment h i D e) (empty h i)

theorem parameters (hz : Form xs .D (p,q)) : (orbitTable D e).Parameters D h i (p,q) := by
  by_cases hf : Fits xs .D (p,q)
  · have hr : reduced xs .D (p,q) = (p-rankB xs .D,q-rankB xs .D) := by rw [rankB_eq h]; rfl
    rw [OrbitTable.Parameters,ite_eq_left hf,hr]
    let F := family h i D e hz hf
    let J := crossD xs
    let V (a : (enlarged D e).C) (z : Restriction.Piece (enlarged D e) J a) :=
      (orbitTable D e).row ⟨a,z⟩
    exact ⟨fun y ↦ F.place y.1,F.divide V
      (Restriction.partition (enlarged D e) J (fun g ↦ integral_mem (D g)))⟩
  · rw [OrbitTable.Parameters,ite_eq_right hf]
    exact ⟨fun y ↦ (excluded h hf e).false y.1⟩

theorem representatives (hz : Form xs .D (p,q)) :
    (orbitTable D e).Representatives D h i (p,q) :=
  (parameters h i D e hz).representatives

end BMSZ.Counting.CartanD
