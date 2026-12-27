import CombUnipotent.MYD.StarMarkCoefficient

/-! # Quaternionic lifts as maps between the free groups of (9.30) -/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open BMSZ.Analysis SYD _root_.ILS
open scoped Classical
variable {s : Kind} {E F : ILS} {xs : DualPart} {z w : Signs} {δ : ℕ}

/-- Nonempty source and target force even defect. This also explains the
half-integral truncation issue for C* if the target admits no signed diagram. -/
theorem star_even (hq : quaternionic s) (he : Typed s.dual E) (hf : Typed s F)
    (hs : HasShape E.unmark (DualPart.addFirst δ xs.tail)) (ht : HasShape F.unmark xs) :
    δ % 2 = 0 := by
  have hr : first (cols E.unmark) = first (DualPart.addFirst δ xs.tail) := hs 0
  have hu : second (cols F.unmark) = second xs := ht 1
  rw [first_cols,first_addFirst,first_tail] at hr
  rw [second_cols] at hu
  have he' := he.signed.rows_even (by rwa [quaternionic_dual])
  have hf' := hf.signed.tail.rows_even (by rwa [quaternionic_dual])
  omega

/-- Zero is the only map into the free group on an empty target fibre. -/
theorem star_odd_empty (hq : quaternionic s) (he : Typed s.dual E)
    (hs : HasShape E.unmark (DualPart.addFirst δ xs.tail)) (hd : δ % 2 ≠ 0) (z : Signs) :
    markedFibre s xs z = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨F,hf,ht,_,_⟩
  exact hd (star_even hq he hf hs ht)

/-- The two star maps, with the empty-target convention for odd defect. -/
def starTheta (s : Kind) (xs : DualPart) (z : Signs) (δ : ℕ) :
    MarkedCycle →ₗ[ℤ] MarkedCycle :=
  if δ % 2 = 0 then
    if s = .Cstar then cStar z (δ/2) else dStar xs (δ/2)
  else 0

private theorem star_cases (hq : quaternionic s) : s = .Cstar ∨ s = .Dstar := by
  cases s <;> simp [quaternionic] at hq ⊢

theorem starTheta_coeff (hq : quaternionic s) (hp : Partition (orthogonal s) xs)
    (he : Typed s.dual E) (hf : Typed s F)
    (hs : HasShape E.unmark (DualPart.addFirst δ xs.tail)) (ht : HasShape F.unmark xs) :
    starTheta s xs (sig F.unmark) δ (generator E) F.marked =
      if Descends F.unmark E.unmark then 1 else 0 := by
  have hd := star_even hq he hf hs ht
  rw [starTheta,ite_eq_left hd]
  have hs' : HasShape E.unmark (DualPart.addFirst (2*(δ/2)) xs.tail) := by
    rwa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)]
  rcases star_cases hq with rfl | rfl
  · rw [ite_eq_left rfl]; exact cStar_coeff hp.sorted he hf hs' ht
  · rw [ite_eq_right (by decide)]; exact dStar_coeff hp he hf hs' ht

theorem starTheta_target (hq : quaternionic s) (hp : Partition (orthogonal s) xs)
    (he : Typed s.dual E) (hs : HasShape E.unmark (DualPart.addFirst δ xs.tail))
    (hz : z.1 + z.2 = xs.sum) (hr : RowOK s z) :
    starTheta s xs z δ (generator E) ∈ Submodule.span ℤ (markedFibre s xs z) := by
  rw [starTheta]
  split
  · next hd =>
    have hs' : HasShape E.unmark (DualPart.addFirst (2*(δ/2)) xs.tail) := by
      rwa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)]
    rcases star_cases hq with rfl | rfl
    · rw [ite_eq_left rfl]
      rcases cStar_target hp he hs' hz with h|h
      · rw [h]; exact Submodule.zero_mem _
      · exact Submodule.subset_span h
    · rw [ite_eq_right (by decide)]
      change z.1 = z.2 at hr
      rw [show z = eqPair (xs.sum/2) by simp only [Prod.ext_iff,eqPair]; omega]
      exact dStar_target hp he hs' (by omega)
  · rw [LinearMap.zero_apply]; exact Submodule.zero_mem _

/-- The source is exactly the descent in Lemma 4.4. Both real forms are fixed. -/
theorem starTheta_maps (hq : quaternionic s) (hp : Partition (orthogonal s) xs)
    (w : Signs) (hz : z.1 + z.2 = xs.sum) (hr : RowOK s z) :
    (Submodule.span ℤ (markedFibre s.dual (DualPart.momentDescent xs (w.1+w.2)) w)).map
      (starTheta s xs z (w.1+w.2-xs.tail.sum)) ≤ Submodule.span ℤ (markedFibre s xs z) := by
  rw [Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,⟨E,he,hs,_,rfl⟩,rfl⟩
  exact starTheta_target hq hp he hs hz hr

theorem starTheta_good (hq : quaternionic s) (h : Situation s xs E.unmark)
    (ht : Typed s.dual E) (hz : z.1 + z.2 = xs.sum) (hr : RowOK s z) :
    starTheta s xs z ((cols E.unmark).sum-xs.tail.sum) (generator E) =
      starLift s z (generator E) := by
  rw [(star_delta hq h).1,Nat.sub_self,starTheta,ite_eq_left rfl]
  rcases star_cases hq with rfl | rfl
  · rw [ite_eq_left rfl]; exact cStar_zero z (generator_mem ht)
  · rw [ite_eq_right (by decide)]
    change z.1 = z.2 at hr
    rw [show z = eqPair (xs.sum/2) by simp only [Prod.ext_iff,eqPair]; omega]
    exact dStar_zero h (by omega) ht

end BMSZ.Orbit.MYD.Theta
