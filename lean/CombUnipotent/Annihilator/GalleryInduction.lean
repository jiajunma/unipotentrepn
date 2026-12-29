import CombUnipotent.Annihilator.GalleryStep
import CombUnipotent.Annihilator.ChamberGallery
import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.PairingStep
import CombUnipotent.Annihilator.FullWeights

/-! # A gallery across nonintegral walls for an entire component -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- A left descent of a positive representative cannot be integral
at any point in the component. -/
theorem gallery_nonintegral (ν : B.Weight) (d : R.weyl)
    (hp : R.PositiveRepresentative ν d) (a : R.simples)
    (hn : -(d⁻¹).val a.val.val ∈ R.positive) (u : R.integralGroup ν) :
    ¬ R.integral ((d * u.val).val ν) a.val.val := by
  let b : R.positive := ⟨-(d⁻¹).val a.val.val,hn⟩
  have hb : d.val b.val = -a.val.val := by
    change d.val (-(d.val.symm a.val.val)) = -a.val.val
    rw [map_neg,LinearEquiv.apply_symm_apply]
  obtain ⟨K⟩ := D.invariant_form B.reductive
  rintro ⟨n,he⟩
  have hi : R.integral (u.val.val ν) b.val := by
    have h := R.negative_coroot K d (R.invariant_pair K d) a.val b hb (u.val.val ν)
    change d.val (u.val.val ν) (R.coroot a.val.val) = (n : ℂ) at he
    rw [he] at h
    exact ⟨-n,by rw [Int.cast_neg,h,neg_neg]⟩
  have hu : u.val.val ν - ν ∈ R.fullWeights.Q := R.fullWeights.integral_le ν u.prop
  have h := R.fullWeights.Q.neg_mem hu
  rw [neg_sub] at h
  have he := hp b.val b.prop (R.moved_integral (R.fullWeights.integral h) b hi)
  exact R.neg_not_positive a.val (hb ▸ he)

/-- Induction on the number of inverted positive roots. At each step
the *same* root is nonintegral for all labels in the integral orbit. -/
theorem gallery_induction [Fintype R.weyl] (ν : B.Weight) (P : R.weyl → Prop)
    (one : P 1)
    (step : ∀ d, R.PositiveRepresentative ν d → ∀ a : R.simples,
      (∀ u : R.integralGroup ν, ¬ R.integral ((d * u.val).val ν) a.val.val) →
      P (R.reflection a.val * d) → P d) :
    ∀ d, R.PositiveRepresentative ν d → P d := by
  let s := fun d : R.weyl ↦ R.positive.filter fun x ↦ d.val x ∈ R.positive
  have aux (n : ℕ) : ∀ d, R.PositiveRepresentative ν d →
      R.positive.card - (s d).card < n → P d := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro d hd hn
      by_cases he : d = 1
      · exact he.symm ▸ one
      obtain ⟨a,ha⟩ := R.simple_inversion d he
      apply step d hd a (R.gallery_nonintegral ν d hd a ha)
      apply ih _ (R.gallery_stays d a ha ν hd)
      have ht : (s d).card < (s (R.reflection a.val * d)).card :=
        Finset.card_lt_card (R.gallery_progress d a ha)
      have hu : (s (R.reflection a.val * d)).card ≤ R.positive.card :=
        Finset.card_filter_le _ _
      omega
  exact fun d hd ↦ aux (R.positive.card+1) d hd (by omega)

end BMSZ.Counting.Continuation.AV.Flag.Roots
