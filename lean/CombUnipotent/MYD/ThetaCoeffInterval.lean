import CombUnipotent.MYD.ThetaCoeffCM
import Mathlib.Order.Interval.Finset.Nat

/-! # Exact interval of surviving cuts in (9.32) for C and M -/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS _root_.ACResult
open scoped Classical
variable {γ : RootType} {E : ILS} {xs : DualPart} {j : ℤ} {i δ : ℕ}

/-- The first coordinate of each surviving cut. Only positive marked
multiplicities are available for nonzero removal. -/
def cutRange (E : ILS) (δ : ℕ) : Finset ℕ :=
  Finset.Icc (δ - (mark E).2.toNat) (min δ (mark E).1.toNat)

theorem cutRange_iff :
    i ∈ cutRange E δ ↔ i ≤ δ ∧ E.contains (intPair (i,δ-i)) := by
  rw [cutRange,Finset.mem_Icc]
  cases E with
  | nil =>
    rw [show mark [] = (0,0) from rfl]
    simp only [ILS.contains,intPair,Prod.ext_iff]; omega
  | cons x E =>
    rw [show mark (x :: E) = x from rfl]
    simp only [ILS.contains,intPair]; omega

theorem cutRange_card (E : ILS) (δ : ℕ) :
    (cutRange E δ).card = min δ (mark E).1.toNat + 1 - (δ - (mark E).2.toNat) :=
  Nat.card_Icc _ _

theorem cutRange_nonempty :
    (cutRange E δ).Nonempty ↔ δ ≤ (mark E).1.toNat + (mark E).2.toNat := by
  rw [← Finset.card_ne_zero,cutRange_card]
  omega

/-- The marked diagram produced by one cut of (9.32). -/
def cmImage (xs : DualPart) (j : ℤ) (E : ILS) (δ i : ℕ) : ILS :=
  ILS.charTwistCM (intPair (eqPair ((first xs-second xs)/2)) ::
    E.truncate (intPair (i,δ-i))) j

theorem cmImage_unmark (xs : DualPart) (j : ℤ) (E : ILS) (δ i : ℕ) :
    (cmImage xs j E δ i).unmark = eqPair ((first xs-second xs)/2) ::
      (E.truncate (intPair (i,δ-i))).unmark := by
  rw [cmImage,unmark_T,unmark_cons,abs_int]

theorem cmImage_cut (hi : i ∈ cutRange E δ) (xs : DualPart) (j : ℤ) :
    CutTail (i,δ-i) E.unmark (cmImage xs j E δ i).unmark := by
  rw [cmImage_unmark]
  exact contains_unmark (cutRange_iff.mp hi).2

theorem cmImage_signed_inj (xs : DualPart) (j : ℤ) (E : ILS) (δ : ℕ) :
    Set.InjOn (fun i ↦ point (cmImage xs j E δ i).unmark) ↑(cutRange E δ) := by
  intro i hi l hl hp
  have he := (fc_sig_congr (point_tail hp)).2
  have hu := (cmImage_cut hi xs j).unique
  rw [he,(cmImage_cut hl xs j).unique] at hu
  exact (congrArg Prod.fst hu).symm

theorem cmImage_marked_inj (xs : DualPart) (j : ℤ) (E : ILS) (δ : ℕ) :
    Set.InjOn (fun i ↦ (cmImage xs j E δ i).marked) ↑(cutRange E δ) :=
  fun _ hi _ hl he ↦ cmImage_signed_inj xs j E δ hi hl (marked_point_congr he)

theorem cm_sum (hm : γ = .C ∨ γ = .M) (hp : Partition false xs) (j : ℤ) (E : ILS) (δ : ℕ) :
    cm γ j δ (diagonal xs) (generator E) =
      ∑ i ∈ cutRange E δ, generator (cmImage xs j E δ i) := by
  have hr : cutRange E δ = (Finset.range (δ+1)).filter fun i ↦
      E.contains (intPair (i,δ-i)) := by
    ext i
    rw [cutRange_iff,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  have hd : (diagonal xs,diagonal xs) = Augment.double (eqPair ((first xs-second xs)/2)) := by
    have hh := first_pair hp.parity
    have hl := second_le_first hp.sorted
    simp only [diagonal,Augment.double,eqPair,Prod.ext_iff]; omega
  have ha : RowOK (ordinary γ) (eqPair ((first xs-second xs)/2)) := by
    rcases hm with rfl|rfl <;> rfl
  rw [cm,LinearMap.comp_apply,LinearMap.comp_apply,split,LinearMap.sum_apply,
    map_sum,map_sum,hr,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
    show ((i : ℤ),((δ-i : ℕ) : ℤ)) = intPair (i,δ-i) from rfl,truncate_generator]
  split
  · rw [hd,Augment.marked_generator ha,T_generator]; rfl
  · rw [map_zero,map_zero]

end BMSZ.Orbit.MYD.Theta
