import CombUnipotent.MYD.TypedThetaCorrection

/-! # Target shape and signature of ordinary theta lifts at general defect

Use the whole descended shape in the source. The two orthogonal
formulas are distinguished even on diagrams supported in length one.
-/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS _root_.ACResult
variable {γ : RootType} {z a : Signs} {E : ILS} {k δ : ℕ} {xs : DualPart}

theorem bdCorrected_target (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hE : MYD.Typed (ordinary γ).dual E) (hxs : xs.SortedGE)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail))
    (hz : z.1 + z.2 = xs.sum) :
    bdCorrected γ z.1 z.2 k (generator E) = 0 ∨
      bdCorrected γ z.1 z.2 k (generator E) ∈ markedFibre (ordinary γ) xs z := by
  by_cases hn : bdWith γ z.1 z.2 k (2*k) (generator E) = 0
  · exact .inl hn
  · exact .inr ((bdWith_fibre_iff ho hE hxs hs hz hn).mpr rfl)

theorem bd_printed_wrong (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) (hk : 0 < k)
    (hn : bd γ z.1 z.2 k (generator E) ≠ 0) (xs : DualPart) :
    bd γ z.1 z.2 k (generator E) ∉ markedFibre (ordinary γ) xs z := by
  rw [← bdWith_printed] at hn ⊢
  rintro ⟨F,_,_,hf,he⟩
  have hh := (bdWith_signature_iff ho hn).mp ⟨F,he.symm,hf⟩
  omega

/-- Positive defect with nonzero outputs in the two orthogonal types.
Choose the parity of p+q according to the intended target. -/
theorem bd_printed_family (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hk : 0 < k) (hp : k ≤ z.1) (hq : k ≤ z.2) :
    let X : ILS := [intPair (k,k)]
    let ys : DualPart := [z.1+z.2]
    MYD.Typed (ordinary γ).dual X ∧ HasShape X.unmark (DualPart.momentDescent ys (2*k)) ∧
      bd γ z.1 z.2 k (generator X) ≠ 0 ∧
      bd γ z.1 z.2 k (generator X) ∉ markedFibre (ordinary γ) ys z ∧
      bdCorrected γ z.1 z.2 k (generator X) ∈ markedFibre (ordinary γ) ys z := by
  intro X ys
  have hem : ILS.unmark [] = [] := rfl
  have ht : MYD.Typed (ordinary γ).dual X := by
    refine ⟨(allowed_int _ _).mpr ?_,trivial⟩
    rcases ho with rfl|rfl|rfl <;> rfl
  have hs : HasShape X.unmark (DualPart.addFirst (2*k) ys.tail) := by
    intro i
    simp [X,ys,unmark_cons,hem,abs_int,cols,rows,DualPart.addFirst,hk.ne',two_mul]
  have hc : X.contains ((k : ℤ),k) := by simp [X,intPair,ILS.contains]
  have hw : bdWeight z.1 z.2 k X = Augment.double (z.1-k,z.2-k) := by
    simp [bdWeight,X,unmark_sig,unmark_fc,unmark_cons,hem,abs_int,sig,fc,Augment.double]
    omega
  have hn : bd γ z.1 z.2 k (generator X) ≠ 0 := by
    rw [← bdWith_printed]
    exact (bdWith_survives ho).mpr ⟨hc,_,hw⟩
  have hw' : bdWeight z.1 z.2 (2*k) X = Augment.double z := by
    simp [bdWeight,X,unmark_sig,unmark_fc,unmark_cons,hem,abs_int,sig,fc,Augment.double,
      Prod.ext_iff]
    omega
  have hn' : bdWith γ z.1 z.2 k (2*k) (generator X) ≠ 0 :=
    (bdWith_survives ho).mpr ⟨hc,_,hw'⟩
  exact ⟨ht,hs,hn,bd_printed_wrong ho hk hn ys,
    (bdWith_fibre_iff ho ht (by simp [ys,List.sortedGE_iff_pairwise]) hs (by simp [ys]) hn').mpr rfl⟩

private theorem diagonal_shape (hxs : xs.SortedGE) {F : SYD}
    (hs : HasShape F xs.tail) (hd : a.1+a.2 = first xs - second xs) :
    HasShape (a :: F) xs := by
  intro i
  cases i with
  | zero =>
    have he : first (cols F) = first xs.tail := hs 0
    rw [first_cols,first_tail] at he
    change a.1 + a.2 + rows F = first xs
    have := second_le_first hxs
    omega
  | succ i =>
    rw [get_tail,tail_cols,List.tail_cons,hs,get_tail xs]

private theorem cm_target_term (hm : γ = .C ∨ γ = .M)
    (hE : MYD.Typed (ordinary γ).dual E) (hxs : Partition false xs)
    (ha : a.1 + a.2 = δ) (hs : HasShape E.unmark (DualPart.addFirst δ xs.tail))
    (j : ℤ) :
    linearT j (Augment.marked (ordinary γ) (diagonal xs,diagonal xs)
      (linearTruncate (intPair a) (generator E))) ∈
        Submodule.span ℤ (markedFibre (ordinary γ) xs (eqPair (xs.sum/2))) := by
  have ht : ordinary γ = .C ∨ ordinary γ = .M := by rcases hm with rfl|rfl <;> decide
  have h₁ : free (ordinary γ).dual := (free_iff _).mpr (by rcases hm with rfl|rfl <;> decide)
  have hd : oddFree (ordinary γ) = false := by rcases hm with rfl|rfl <;> rfl
  have hp := first_pair hxs.parity
  have hl := second_le_first hxs.sorted
  let r := (first xs - second xs) / 2
  have he : (diagonal xs,diagonal xs) = Augment.double (r,r) := by
    simp only [diagonal,Augment.double,r,Prod.mk.injEq]
    omega
  have hok : RowOK (ordinary γ) (r,r) := by simp [RowOK,hd]
  rw [truncate_generator]
  split
  · next hc =>
    rw [he,Augment.marked_generator hok,T_generator]
    have hF : MYD.Typed (ordinary γ) (intPair (r,r) :: E.truncate (intPair a)) :=
      ⟨(allowed_int _ _).mpr hok,hE.truncate (allowed_free h₁ _) hc⟩
    have hs' : HasShape (ILS.unmark (intPair (r,r) :: E.truncate (intPair a))) xs := by
      rw [unmark_cons,abs_int]
      exact diagonal_shape hxs.sorted (cut_shape hc (ha.symm ▸ hs)) (by dsimp [r]; omega)
    refine Submodule.subset_span ⟨_,hF.charTwistCM ht j,?_,?_,rfl⟩
    · rwa [unmark_T]
    · rw [unmark_T]
      have hb := hF.signed.balanced hd
      have hu := (sig_total _).trans (hs'.size hxs.sorted)
      rw [eqPair,Prod.ext_iff]; omega
  · rw [map_zero,map_zero]; exact Submodule.zero_mem _

/-- Every surviving summand of (9.32) has the target shape and signature,
including all truncations for an arbitrary defect and either exponent convention. -/
theorem cm_target (hm : γ = .C ∨ γ = .M)
    (hE : MYD.Typed (ordinary γ).dual E) (hxs : Partition false xs)
    (hs : HasShape E.unmark (DualPart.addFirst δ xs.tail)) (j : ℤ) :
    cm γ j δ (diagonal xs) (generator E) ∈
      Submodule.span ℤ (markedFibre (ordinary γ) xs (eqPair (xs.sum/2))) := by
  rw [cm,LinearMap.comp_apply,LinearMap.comp_apply,split,LinearMap.sum_apply,map_sum,map_sum]
  apply Submodule.sum_mem
  intro i hi
  have hh := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [← Nat.cast_sub hh]
  exact cm_target_term (a := (i,δ-i)) hm hE hxs (Nat.add_sub_of_le hh) hs j

end BMSZ.Orbit.MYD.Theta
