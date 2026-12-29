import CombUnipotent.Annihilator.NestedProof
import CombUnipotent.Annihilator.PositiveBracket
import CombUnipotent.Annihilator.SimpleSigns
import CombUnipotent.Annihilator.Generators
import CombUnipotent.Annihilator.GeneratedOrbits

/-! # Increasing positive support at a nonintegral wall -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Wall Module
open scoped Classical

theorem simple_inversion {D : LieData} {B : Flag D} (R : B.Roots) [Fintype R.weyl] (d : R.weyl) (hd : d ≠ 1) :
  ∃ a : R.simples, -(d⁻¹).val a.val.val ∈ R.positive :=
  by
    classical
    obtain ⟨q, hq, hr, hdq⟩ := R.root_geometry.dominant 0
    rw [zero_add] at hr hdq
    have hp := R.pairing_dom (R.lattice_integer hq) hr hdq
    by_contra h
    have hnot : ∀ a : R.simples, -(d⁻¹).val a.val.val ∉ R.positive := by
      intro a ha
      exact h ⟨a, ha⟩
    have hsimp : ∀ a : R.simples, (d⁻¹).val a.val.val ∈ R.positive := by
      intro a
      rcases R.root_images (d⁻¹) a.val with ha | ha
      · exact ha
      · exact (hnot a ha).elim
    have hs : ∀ a : R.simples, 0 < R.pairing ((d⁻¹).val a.val.val) q := by
      intro a
      exact hp ⟨(d⁻¹).val a.val.val, hsimp a⟩
    have hext := R.extend_positive q hp (d⁻¹) hs
    have hfix : ∀ b : R.positive, (d⁻¹).val b.val ∈ R.positive := by
      intro b
      rcases R.root_images (d⁻¹) b with hb | hb
      · exact hb
      · exfalso
        have hneg := hp ⟨-(d⁻¹).val b.val, hb⟩
        rw [R.pairing_neg_left] at hneg
        have hpos := hext b
        linarith
    have hdinv : d⁻¹ = 1 := R.fixes_positive R.root_geometry (d⁻¹) hfix
    exact hd (inv_eq_one.mp hdinv)

theorem gallery_stays {D : LieData} {B : Flag D} (R : B.Roots) (d : R.weyl) (a : R.simples)
    (hn : -(d⁻¹).val a.val.val ∈ R.positive) (ν : B.Weight) (hp : R.PositiveRepresentative ν d) :
  R.PositiveRepresentative ν (R.reflection a.val * d) :=
  by
    intro α hα hint
    have hd : d.val α ∈ R.positive := hp α hα hint
    have hne : (⟨d.val α, hd⟩ : R.positive) ≠ a.val := by
      intro hEq
      have hval : d.val α = a.val.val :=
        congrArg (fun b : R.positive => b.val) hEq
      have hαeq : α = (d⁻¹).val a.val.val := by
        calc
          α = d.val.symm (d.val α) := (d.val.symm_apply_apply α).symm
          _ = d.val.symm a.val.val := by rw [hval]
          _ = (d⁻¹).val a.val.val := by rfl
      have hnegα : -α ∈ R.positive := by
        rw [hαeq]
        exact hn
      exact (R.neg_not_positive (⟨α, hα⟩ : R.positive)) hnegα
    exact R.simple_preserves a ⟨d.val α, hd⟩ hne

end BMSZ.Counting.Continuation.AV.Flag.Roots
