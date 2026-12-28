import CombUnipotent.Theory.GoodIntegralOscillatorQuatFirst
import CombUnipotent.Theory.SiegelTubeAxis

/-! # The actual compact determinant lines are simple -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace Quat

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)
  (hs : Setup s xs q) (hc : s = .Cstar) {r : ℕ} (hr : xs.sum = 2 * r)
  (hψ : u.frame.native.Natural ψ)

open SiegelBarrier (Simple first)
variable {x : L.X} {m : ℤ}

theorem acts (hx : Circle.mode B m x) :
    ∀ y ∈ ℂ ∙ x, SiegelSteps.OnLine L (SiegelFourier.power (det R) m) y := by
  intro y hy a
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hd (b) : B.compact x b = det R b ^ m := hx b
  have he : L.τ (R.native.K.subtype a) x = (det R a ^ m) • x := by
    apply B.inj
    apply ContinuousMap.ext
    intro b
    rw [SiegelFourier.translate,map_smul,smul_apply,smul_eq_mul,hd,hd,map_mul,mul_zpow,mul_comm]
  rw [map_smul,smul_comm]
  exact congrArg (c • ·) he

theorem simple (hx : Circle.mode B m x) : Simple L (ℂ ∙ x) := by
  have h : B.compact x 1 = det R 1 ^ m := hx 1
  have hn : x ≠ 0 := by intro he; simp [he] at h
  refine ⟨fun a y hy ↦ ?_,inferInstance,(ℂ ∙ x).ne_bot_iff.mpr
    ⟨x,Submodule.mem_span_singleton_self x,hn⟩,?_⟩
  · rw [acts B hx _ hy a]
    exact Submodule.smul_mem _ _ hy
  intro W hw _ hn
  obtain ⟨w,hw',hw0⟩ := W.ne_bot_iff.mp hn
  apply Submodule.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hw hw')
  have hcn : c ≠ 0 := fun e ↦ hw0 (hc.symm.trans (by rw [e,zero_smul]))
  rw [← hc] at hw'
  change x ∈ W
  simpa only [inv_smul_smul₀ hcn] using W.smul_mem c⁻¹ hw'

end Quat
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
