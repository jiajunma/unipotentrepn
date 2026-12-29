import CombUnipotent.Annihilator.Coherent
import CombUnipotent.Annihilator.RootPath
import CombUnipotent.Annihilator.CorootUnique
import CombUnipotent.Annihilator.BorelSign

/-! # Transport of bracket-normalized coroots by a Lie lift -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem dual_coroot_of_lift (a b : R.positive)
    (w : D.L ≃ₗ⁅ℂ⁆ D.L) (hw : ∀ H : B.h, w H.val = (R.dualReflect a H).val) :
    ∃ c : R.positive, R.dualReflect a (R.coroot b.val) = R.coroot c.val ∨
      R.dualReflect a (R.coroot b.val) = -R.coroot c.val := by
  -- The pairing with a changes sign under the dual reflection.
  have invol (H : B.h) : R.dualReflect a (R.dualReflect a H) = H := by
    have ha : a.val (R.dualReflect a H) = -a.val H := by
      rw [dualReflect, map_sub, map_smul, smul_eq_mul, R.pair _ a.prop]
      ring
    change R.dualReflect a H - a.val (R.dualReflect a H) • R.coroot a.val = H
    rw [ha, neg_smul, sub_neg_eq_add]
    exact sub_add_cancel _ _
  -- Transport each root vector through the Lie algebra equivalence.
  have transport {μ : B.Weight} {x : D.L} (hx : B.HasRoot μ x) :
      B.HasRoot (R.reflect a μ) (w x) := by
    refine ⟨fun h => hx.1 (w.injective (h.trans (map_zero w).symm)), ?_⟩
    intro H
    have hH : w (R.dualReflect a H).val = H.val := by
      rw [hw, invol]
    calc
      ⁅H.val, w x⁆ = ⁅w (R.dualReflect a H).val, w x⁆ := by rw [hH]
      _ = w ⁅(R.dualReflect a H).val, x⁆ := (w.map_lie _ _).symm
      _ = R.reflect a μ H • w x := by rw [hx.2, map_smul, R.dual_eval]
  obtain ⟨e, f, he, hf, hef⟩ := R.root_pair _ b.prop
  have he' := transport he
  have hf' := transport hf
  rw [map_neg] at hf'
  have hbr : ⁅w e, w f⁆ = (R.dualReflect a (R.coroot b.val)).val := by
    rw [← w.map_lie, hef, hw]
  have ht : R.reflect a b.val (R.dualReflect a (R.coroot b.val)) = 2 := by
    rw [R.dual_eval, invol, R.pair _ b.prop]
  have hne : R.reflect a b.val ≠ 0 := by
    intro h
    rw [h, LinearMap.zero_apply] at ht
    norm_num at ht
  rcases B.positive_or_neg_of_hasRoot hne he' with hp | hn
  · let c : R.positive := ⟨R.reflect a b.val, (R.complete _).mpr hp⟩
    exact ⟨c, Or.inl (R.coroot_unique c he' hf' hbr ht)⟩
  · -- For the negative root, exchange the vectors and negate the coroot.
    let c : R.positive := ⟨-R.reflect a b.val, (R.complete _).mpr hn⟩
    have he'' : B.HasRoot (-c.val) (w e) := by
      change B.HasRoot (- -R.reflect a b.val) (w e)
      rw [neg_neg]
      exact he'
    have hbr' : ⁅w f, w e⁆ = (-R.dualReflect a (R.coroot b.val)).val := by
      change ⁅w f, w e⁆ = -(R.dualReflect a (R.coroot b.val)).val
      rw [← hbr]
      exact (lie_skew _ _).symm
    have ht' : c.val (-R.dualReflect a (R.coroot b.val)) = 2 := by
      change (-R.reflect a b.val) (-R.dualReflect a (R.coroot b.val)) = 2
      rw [LinearMap.neg_apply, map_neg, neg_neg, ht]
    refine ⟨c, Or.inr ?_⟩
    exact neg_eq_iff_eq_neg.mp (R.coroot_unique c hf' he'' hbr' ht')

end BMSZ.Counting.Continuation.AV.Flag.Roots
