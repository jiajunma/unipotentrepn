import CombUnipotent.Annihilator.NestedProof
import CombUnipotent.Annihilator.PositiveBracket
import CombUnipotent.Annihilator.SimpleSigns
import CombUnipotent.Annihilator.Generators
import CombUnipotent.Annihilator.GeneratedOrbits

/-! # The quadratic invariant and coroot transport -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Wall Module
open scoped Classical

theorem invariant_pair {D : LieData} {B : Flag D} (R : B.Roots) (K : D.InvariantForm) (d : R.weyl)
    (μ ν : B.Weight) :
  d.val μ (R.dualElement K (d.val ν)) = μ (R.dualElement K ν) :=
  by
    refine StringOperator.preserved_by_generators
      (G := R.weyl) (X := B.Weight × B.Weight)
      (fun g p => (g.val p.1, g.val p.2))
      (by intro p; rfl)
      (by intro g h p; rfl)
      (Set.range (fun a : R.simples ↦ R.reflection a.val))
      (R.generated R.root_geometry)
      (fun p => p.1 (R.dualElement K p.2) = μ (R.dualElement K ν))
      ?_ ?_ d (μ, ν) rfl
    · intro g hg x
      rcases hg with ⟨a, rfl⟩
      apply Prod.ext
      · exact (R.reflect a.val).symm_apply_apply x.1
      · exact (R.reflect a.val).symm_apply_apply x.2
    · intro g hg x hx
      rcases hg with ⟨a, rfl⟩
      show R.reflect a.val x.1 (R.dualElement K (R.reflect a.val x.2)) =
        μ (R.dualElement K ν)
      calc
        _ = x.1 (R.dualElement K (R.reflect a.val (R.reflect a.val x.2))) :=
          R.dual_reflection K a.val x.1 (R.reflect a.val x.2)
        _ = x.1 (R.dualElement K x.2) := by
          rw [show R.reflect a.val (R.reflect a.val x.2) = x.2 from
            (R.reflect a.val).symm_apply_apply x.2]
        _ = μ (R.dualElement K ν) := hx

theorem negative_coroot {D : LieData} {B : Flag D} (R : B.Roots) (K : D.InvariantForm) (d : R.weyl)
    (hi : ∀ μ ν : B.Weight, d.val μ (R.dualElement K (d.val ν)) = μ (R.dualElement K ν))
    (a b : R.positive) (he : d.val b.val = -a.val) (μ : B.Weight) :
  d.val μ (R.coroot a.val) = -μ (R.coroot b.val) :=
  by
    obtain ⟨c, hc⟩ := R.coroot_form K a
    obtain ⟨t, ht⟩ := R.coroot_form K b
    have hlen : a.val (R.dualElement K a.val) = b.val (R.dualElement K b.val) := by
      have h := hi b.val b.val
      rw [he] at h
      simpa only [map_neg, LinearMap.neg_apply, neg_neg] using h
    have hpa : a.val (R.coroot a.val) = 2 := R.pair _ a.prop
    have hpb : b.val (R.coroot b.val) = 2 := R.pair _ b.prop
    have hc2 : c * a.val (R.dualElement K a.val) = 2 := by
      have h := hc a.val
      rw [hpa] at h
      exact h.symm
    have ht2 : t * a.val (R.dualElement K a.val) = 2 := by
      have h := ht b.val
      rw [hpb, ← hlen] at h
      exact h.symm
    have hq : a.val (R.dualElement K a.val) ≠ 0 := by
      intro hq0
      have hbad := hc2
      rw [hq0, mul_zero] at hbad
      norm_num at hbad
    have hct : c = t := mul_right_cancel₀ hq (hc2.trans ht2.symm)
    have hrel0 := hi b.val μ
    rw [he] at hrel0
    have hrel : b.val (R.dualElement K μ) =
        -a.val (R.dualElement K (d.val μ)) := by
      simpa only [LinearMap.neg_apply] using hrel0.symm
    rw [hc (d.val μ), ht μ, hct, hrel]
    ring

theorem integer_on_chain {D : LieData} {B : Flag D} (R : B.Roots) (K : D.InvariantForm) (a : R.positive) (μ : B.Weight)
    (n : ℕ) (hn : n ≠ 0)
    (he : (μ - n • a.val) (R.dualElement K (μ - n • a.val)) = μ (R.dualElement K μ)) :
  μ (R.coroot a.val) = (n : ℂ) :=
  by
    simp only [← Nat.cast_smul_eq_nsmul ℂ] at he
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at he
    rw [R.dualElement_symm K μ a.val] at he
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hf : (n : ℂ) * (2 * a.val (R.dualElement K μ) -
        (n : ℂ) * a.val (R.dualElement K a.val)) = 0 := by
      linear_combination -he
    have h1 : 2 * a.val (R.dualElement K μ) -
        (n : ℂ) * a.val (R.dualElement K a.val) = 0 :=
      (mul_eq_zero.mp hf).resolve_left hn'
    obtain ⟨c, hc⟩ := R.coroot_form K a
    have h2 : c * a.val (R.dualElement K a.val) = 2 := by
      have h := (hc a.val).symm
      rw [R.pair _ a.prop] at h
      exact h
    rw [hc μ]
    linear_combination (c / 2) * h1 + ((n : ℂ) / 2) * h2

end BMSZ.Counting.Continuation.AV.Flag.Roots
