import CombUnipotent.Theory.GoodIntegralOscillatorQuatActual
import CombUnipotent.Theory.GoodIntegralOscillatorSmallDFirst

/-! # Restrictions of K-stable subspaces to grading rotations -/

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

variable (V : Submodule ℂ L.X)

/-- A radial trace is prescribed only on the unit circle. -/
def traces : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | ∃ x ∈ V, ∀ a : R.native.K, ∀ z : ℂ, Scalar R.space (rep R a.val) z →
    conj z * z = 1 → B.compact x a = f z}
  zero_mem' := ⟨0,V.zero_mem,fun _ _ _ _ ↦ by rw [map_zero]; rfl⟩
  add_mem' := by
    rintro f g ⟨x,hx,hf⟩ ⟨y,hy,hg⟩
    refine ⟨_,V.add_mem hx hy,fun a z ha hz ↦ ?_⟩
    rw [map_add,add_apply,hf a z ha hz,hg a z ha hz]
    rfl
  smul_mem' := by
    rintro c f ⟨x,hx,hf⟩
    refine ⟨_,V.smul_mem c hx,fun a z ha hz ↦ ?_⟩
    rw [map_smul,smul_apply,hf a z ha hz]
    rfl

theorem scalar_mul {a b : R.native.K} {z w : ℂ}
    (ha : Scalar R.space (rep R a.val) z) (hb : Scalar R.space (rep R b.val) w) :
    Scalar R.space (rep R (a*b).val) (z*w) := by
  intro x
  rw [Subgroup.coe_mul,map_mul]
  change (rep R a.val).val ((rep R b.val).val x) = _
  rw [hb,map_smul,ha,smul_smul,mul_comm]

include hs hc in
theorem closed (h : SiegelBarrier.Stable L V) {f : ℂ → ℂ} (hf : f ∈ traces B V)
    {w : ℂ} (hw : conj w * w = 1) : (fun z ↦ f (z*w)) ∈ traces B V := by
  obtain ⟨b,hb,_⟩ := compact (F := F) (k := k) hs hc hw
  obtain ⟨x,hx,hf'⟩ := hf
  refine ⟨_,h b _ hx,fun a z ha hz ↦ ?_⟩
  change B.compact (L.τ (R.native.K.subtype b) x) a = _
  rw [SiegelFourier.translate]
  exact hf' _ _ (scalar_mul ha hb) (by rw [map_mul,mul_mul_mul_comm,hz,hw,one_mul])

end Quat
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
