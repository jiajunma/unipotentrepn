import CombUnipotent.MYD.StarMarkDescent

/-! # Coefficients of the quaternionic theta maps

The combinatorial incidence condition from (4.20) is necessary and
sufficient for coefficient one. The proof covers arbitrary defect and
does not use the geometric coinvariant calculation in (4.18).
-/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
open scoped Classical
variable {s : Kind} {E F : ILS} {G : SYD} {a z : Signs} {xs : DualPart} {k j : ℕ}

theorem starNaive_coeff (hq : quaternionic s) (hf : Typed s F) :
    putMarks (viaNaive s G (sig F.unmark) basis) F.marked =
      if point F.unmark.tail = point G then 1 else 0 := by
  split
  · next he =>
    rw [← naive_congr he,Quaternionic.naive_recover hf.signed _ rfl,putMarks_basis,
      hf.star_positive hq,generator,Finsupp.single_eq_same]
  · next hn =>
    rw [viaNaive]
    split
    · rw [putMarks_basis,generator]
      apply Finsupp.single_eq_of_ne
      intro he
      have hp := congrArg forgetPoint he
      rw [forgetPoint_eq,forgetPoint_eq,positive_unmark] at hp
      exact hn (point_tail hp)
    · rw [map_zero]; rfl

theorem starCut_coeff (hq : quaternionic s) (he : Typed s.dual E) (hf : Typed s F)
    (ha : RowOK s.dual a) :
    starLift s (sig F.unmark) (linearTruncate (intPair a) (generator E)) F.marked =
      if CutTail a E.unmark F.unmark then 1 else 0 := by
  have hfree : ¬free s.dual := by
    intro ht
    have := ht.2
    simp [hq] at this
  have hs := truncation_square ((allowed_int _ _).mpr ha) (.inl hfree) he
  rw [starLift,LinearMap.comp_apply,LinearMap.comp_apply,← hs,abs_int,
    forget_generator,signedTruncate_basis,signedCut]
  split
  · next h =>
    rw [signedNaive_basis,starNaive_coeff hq hf,CutTail,and_iff_right h]
    split_ifs <;> rfl
  · next h =>
    rw [map_zero,map_zero,ite_eq_right (fun hc ↦ h hc.1)]
    rfl

/-- The repaired C* operator realizes exactly the signed descent relation. -/
theorem cStar_coeff (hp : xs.SortedGE) (he : Typed .Dstar E) (hf : Typed .Cstar F)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail)) (ht : HasShape F.unmark xs) :
    cStar (sig F.unmark) k (generator E) F.marked =
      if Descends F.unmark E.unmark then 1 else 0 := by
  rw [cStar_cut _ _ (generator_mem he)]
  refine (starCut_coeff (a := eqPair k) (s := .Cstar) rfl he hf rfl).trans ?_
  exact if_congr ⟨CutTail.descends,fun h ↦ h.cStar hp he.signed hf.signed hs ht⟩ rfl rfl

/-- Every even D* cut is followed by the naive operator on the shortened tail. -/
theorem dStarTerm_cut (hp : Partition (orthogonal .Dstar) xs) (ht : Typed .Cstar E)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail))
    (hn : xs.sum % 2 = 0) (hj : j ≤ k) :
    dStarTerm xs k j (generator E) =
      starLift .Dstar (eqPair (xs.sum/2)) (linearTruncate (intPair (dIndex k j)) (generator E)) := by
  rw [dStarTerm]
  dsimp only
  rw [LinearMap.comp_apply,truncate_generator]
  split
  · next he =>
    have ht' := ht.truncate ((allowed_int _ _).mpr (dIndex_ok k j)) he
    rw [show 2*k = (dIndex k j).1 + (dIndex k j).2 by simp only [dIndex]; omega] at hs
    have hh := cut_situation (s := .Dstar) rfl hp ht (dIndex_ok k j) he hs
    rw [← Nat.cast_sub (second_le_first hp.sorted),starLift_D hh hn ht']
  · rw [map_zero,map_zero]

theorem dStarTerm_coeff (hp : Partition (orthogonal .Dstar) xs)
    (he : Typed .Cstar E) (hf : Typed .Dstar F)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail)) (ht : HasShape F.unmark xs)
    (hj : j ≤ k) :
    dStarTerm xs k j (generator E) F.marked =
      if CutTail (dIndex k j) E.unmark F.unmark then 1 else 0 := by
  have hz := (sig_total F.unmark).trans (ht.size hp.sorted)
  have hb := hf.signed.balanced rfl
  have hu : sig F.unmark = eqPair (xs.sum/2) := by simp only [Prod.ext_iff,eqPair]; omega
  rw [dStarTerm_cut hp he hs (by omega) hj,← hu]
  exact starCut_coeff (s := .Dstar) rfl he hf (dIndex_ok _ _)

/-- The even cuts exhaust the possible descents. Distinct cuts cannot
contribute to the same marked output. -/
theorem dStar_coeff (hp : Partition (orthogonal .Dstar) xs)
    (he : Typed .Cstar E) (hf : Typed .Dstar F)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail)) (ht : HasShape F.unmark xs) :
    dStar xs k (generator E) F.marked =
      if Descends F.unmark E.unmark then 1 else 0 := by
  rw [dStar,LinearMap.sum_apply,sum_apply]
  split
  · next hd =>
    obtain ⟨j,hj,hc⟩ := hd.dStar hp.sorted he.signed hf.signed hs ht
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
      dStarTerm_coeff hp he hf hs ht hj,ite_eq_left hc]
    intro i hi hij
    rw [dStarTerm_coeff hp he hf hs ht (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    apply ite_eq_right
    intro hi'
    have hx := hi'.unique.symm.trans hc.unique
    simp only [dIndex,Prod.ext_iff] at hx
    omega
  · next hn =>
    apply Finset.sum_eq_zero
    intro i hi
    rw [dStarTerm_coeff hp he hf hs ht (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    exact ite_eq_right fun hc ↦ hn hc.descends

end BMSZ.Orbit.MYD.Theta
