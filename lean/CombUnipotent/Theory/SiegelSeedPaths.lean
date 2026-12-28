import CombUnipotent.Theory.SiegelSeedSlice

/-! # The lifted polar deformation respects the given plane and compact inverter -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

variable {R : ClassicalGroup} (H : R.CoverData) (D : Frame R.space)

def reverse (R : ClassicalGroup) : R.G := lift R.space.inverter

theorem reverse_mem (R : ClassicalGroup) : reverse R ∈ R.native.K := by
  change (rep R (lift R.space.inverter)).val ∈ R.space.compactGroup
  rw [projects]
  exact R.space.inverter_compact

include H

theorem polar {g : R.G} (hg : D.Levi (rep R g)) :
    ∃ b : ℝ → R.G, Continuous b ∧ b 0 = 1 ∧
      (∀ t, Keeps D.X (rep R (b t))) ∧
      (∀ t, reverse R * b t * (reverse R)⁻¹ = (b t)⁻¹) ∧
      g * (b (1/4))⁻¹ ∈ R.native.K := by
  obtain ⟨B,hk,hb,hi⟩ := D.polar hg
  refine ⟨fun t ↦ lifted (B.power t),path H B.power_continuous,?_,?_,?_,?_⟩
  · change lifted (B.power 0) = 1
    rw [B.power_zero,at_one H]
  · intro t
    rw [over]
    exact (hb t).1.mul (hb t).1
  · intro t
    apply lift_inverse H
    rw [reverse,projects]
    exact hi t
  · change (rep R (g * (lifted (B.power (1/4)))⁻¹)).val ∈ R.space.compactGroup
    have he : B.power (1/4) * B.power (1/4) = B.power (1/2) := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      change B.scale (1/4) (B.scale (1/4) x) = B.scale (1/2) x
      rw [← mul_apply_eq_comp,← B.scale_add,show (1:ℝ)/4 + 1/4 = 1/2 by norm_num]
    rw [map_mul,map_inv,over,he]
    exact hk

theorem reduce {Z : Type*} (f : R.G → Z)
    (hf : ∀ c : ℝ → R.G, Continuous c → (∀ t, Keeps D.X (rep R (c t))) →
      ∀ t, f (c 0) = f (c t)) {g : R.G} (hg : Keeps D.X (rep R g)) :
    ∃ k ∈ R.native.K, Keeps D.X (rep R k) ∧ f g = f k := by
  have he : f g = f (slice D g) := by
    have h := hf _ (continuous_shear H D g) (shear_keeps D hg) (Real.log 2/4)
    rwa [shear_zero H] at h
  have hL := slice_levi D hg
  obtain ⟨b,hb,h₀,hp,_,hk⟩ := polar H D hL
  let c := fun t ↦ slice D g * (b t)⁻¹
  have hc (t) : Keeps D.X (rep R (c t)) := by
    unfold c
    rw [map_mul,map_inv]
    exact hL.1.mul (hp t).inv
  refine ⟨_,hk,hc _,he.trans ?_⟩
  have ht := hf c (continuous_const.mul hb.inv) hc (1/4)
  simpa only [c,h₀,inv_one,mul_one] using ht

end BMSZ.Theory.SiegelSeed
