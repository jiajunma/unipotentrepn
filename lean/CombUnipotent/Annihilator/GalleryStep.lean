import CombUnipotent.Annihilator.NestedProof
import CombUnipotent.Annihilator.PositiveBracket
import CombUnipotent.Annihilator.SimpleSigns
import CombUnipotent.Annihilator.Generators
import CombUnipotent.Annihilator.GeneratedOrbits

/-! # Progress along a gallery of chambers -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Wall Module
open scoped Classical

theorem gallery_progress {D : LieData} {B : Flag D} (R : B.Roots) (d : R.weyl) (a : R.simples)
    (hn : -(d⁻¹).val a.val.val ∈ R.positive) :
  (R.positive.filter fun x ↦ d.val x ∈ R.positive) ⊂
        (R.positive.filter fun x ↦ (R.reflection a.val * d).val x ∈ R.positive) :=
  by
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxpos : x ∈ R.positive := (Finset.mem_filter.mp hx).1
      have hdxpos : d.val x ∈ R.positive := (Finset.mem_filter.mp hx).2
      apply Finset.mem_filter.mpr
      refine ⟨hxpos, ?_⟩
      change R.reflect a.val (d.val x) ∈ R.positive
      have hne : (⟨d.val x, hdxpos⟩ : R.positive) ≠ a.val := by
        intro h
        have hval : d.val x = a.val.val :=
          congrArg (fun z : R.positive => z.val) h
        have hinv : (d⁻¹).val a.val.val = x := by
          rw [← hval]
          change d.val.symm (d.val x) = x
          exact d.val.symm_apply_apply x
        rw [hinv] at hn
        exact (R.neg_not_positive (⟨x, hxpos⟩ : R.positive)) hn
      exact R.simple_preserves a (⟨d.val x, hdxpos⟩ : R.positive) hne
    · have hdy : d.val (-(d⁻¹).val a.val.val) = -a.val.val := by
        change d.val (-(d.val.symm a.val.val)) = -a.val.val
        rw [map_neg, d.val.apply_symm_apply]
      have hra : R.reflect a.val (-a.val.val) = a.val.val := by
        calc
          R.reflect a.val (-a.val.val) = -R.reflect a.val a.val.val := by
            rw [map_neg]
          _ = -(-a.val.val) := by rw [R.reflect_self a.val]
          _ = a.val.val := neg_neg _
      have hyB : (-(d⁻¹).val a.val.val) ∈
          (R.positive.filter fun x ↦ (R.reflection a.val * d).val x ∈ R.positive) := by
        apply Finset.mem_filter.mpr
        refine ⟨hn, ?_⟩
        change R.reflect a.val (d.val (-(d⁻¹).val a.val.val)) ∈ R.positive
        rw [hdy, hra]
        exact a.val.property
      have hyA : (-(d⁻¹).val a.val.val) ∉
          (R.positive.filter fun x ↦ d.val x ∈ R.positive) := by
        intro hy
        have hdypos := (Finset.mem_filter.mp hy).2
        rw [hdy] at hdypos
        exact R.neg_not_positive a.val hdypos
      intro hrev
      exact hyA (hrev hyB)

end BMSZ.Counting.Continuation.AV.Flag.Roots
