import CombUnipotent.Annihilator.RootTuples
import CombUnipotent.Annihilator.WeylDifference

/-! # The fixed vectors in the root span

Average over the finite tuples of root images. Finiteness of the action
on the full weight space is not assumed.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem root_span_fixed [Finite R.rootTuples] (μ : B.Weight)
    (hm : μ ∈ Submodule.span ℂ (R.positive : Set B.Weight))
    (hf : ∀ w : R.weyl, w.val μ = μ) : μ = 0 := by
  letI : Fintype R.rootTuples := Fintype.ofFinite _
  haveI : Nonempty R.rootTuples := ⟨⟨_, 1, rfl⟩⟩
  have has (t : R.rootTuples) :
      ∃ w : R.weyl, (fun a : R.positive ↦ w.val a.val) = t.val := t.prop
  choose w hw using has
  let S : Module.End ℂ B.Weight := ∑ t, (w t).val.toLinearMap
  have hs (x : B.Weight) : S x = ∑ t, (w t).val x := by
    simp only [S, LinearMap.sum_apply, LinearEquiv.coe_coe]
  have hp : Submodule.span ℂ (R.positive : Set B.Weight) ≤ LinearMap.ker S := by
    apply Submodule.span_le.mpr
    intro α ha
    let a : R.positive := ⟨α, ha⟩
    obtain ⟨p, h⟩ := R.tuple_reflection a
    have he (t : R.rootTuples) : (w t).val α = t.val a := congrFun (hw t) a
    change S α = 0
    rw [hs]
    simp only [he]
    have hn := Equiv.sum_comp p (fun t : R.rootTuples ↦ t.val a)
    simp only [h, Finset.sum_neg_distrib] at hn
    have hz : (2 : ℂ) • (∑ t : R.rootTuples, t.val a) = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp hn
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hz := LinearMap.mem_ker.mp (hp hm)
  rw [hs] at hz
  simp only [hf, Finset.sum_const, Finset.card_univ] at hz
  have hn : (Fintype.card R.rootTuples : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [← Nat.cast_smul_eq_nsmul ℂ] at hz
  exact (smul_eq_zero.mp hz).resolve_left hn

theorem coroot_action_injective [Finite R.rootTuples] :
    Function.Injective (fun w : R.weyl ↦ fun a : R.positive ↦
      fun μ : B.Weight ↦ w.val μ (R.coroot a.val)) := by
  intro u v huv
  apply Subtype.ext
  apply LinearEquiv.ext
  intro μ
  apply sub_eq_zero.mp
  apply R.root_span_fixed
  · have h := (Submodule.span ℂ (R.positive : Set B.Weight)).sub_mem
      (R.weyl_difference u μ) (R.weyl_difference v μ)
    rwa [sub_sub_sub_cancel_right] at h
  · apply R.fixed_of_zero_pairing
    intro a
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact congrFun (congrFun huv a) μ

end BMSZ.Counting.Continuation.AV.Flag.Roots
