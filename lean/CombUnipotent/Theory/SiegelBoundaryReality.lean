import CombUnipotent.Theory.SiegelBoundaryDet

/-! # From the compact value of a vacuum line to its phase on the parabolic -/

noncomputable section

namespace BMSZ.Theory.SiegelBoundary
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed
variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
  (D : Frame R.space) (ph : d.Phases)

variable (hr : ∀ g ∈ R.native.K, Keeps D.X (rep R g) → conj (vacuum d g) = vacuum d g)
include ph

include hr in
theorem real_levi {g : R.G} (hg : D.Levi (rep R g)) : conj (vacuum d g) = vacuum d g := by
  obtain ⟨b,_,_,hb,hi,hk⟩ := polar ph.large D hg
  let k := g * (b (1/4))⁻¹
  have hx : Keeps D.X (rep R k) := by
    rw [show k = g * (b (1/4))⁻¹ from rfl,map_mul,map_inv]
    exact hg.1.mul (hb _).inv
  have he : vacuum d g = vacuum d k * vacuum d (b (1/4)) :=
    ((congrArg (vacuum d) (inv_mul_cancel_right g (b (1/4)))).symm.trans (vacuum_left d hk _))
  rw [he,map_mul,hr _ hk hx,vacuum_real d (hi _)]

include hr in
theorem phase_square {g : R.G} (hg : Keeps D.X (rep R g)) :
    SiegelSeed.phase d D g ^ 2 = 1 := by
  let z := vacuum d (slice D g)
  have h : z ^ 2 = (‖z‖ : ℂ)^2 := by
    have he := Complex.mul_conj z
    rw [real_levi d D ph hr (slice_levi D hg),Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow,← sq] at he
    exact he
  change (z / ‖z‖)^2 = 1
  rw [div_pow,h,div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (vacuum_ne d _))))]

theorem phase_trivial (h : ∀ g ∈ R.native.K, Keeps D.X (rep R g) → vacuum d g = 1)
    {g : R.G} (hg : Keeps D.X (rep R g)) : SiegelSeed.phase d D g = 1 := by
  have hr' : ∀ g ∈ R.native.K, Keeps D.X (rep R g) → conj (vacuum d g) = vacuum d g :=
    fun x hk hx ↦ by rw [h x hk hx,map_one]
  obtain ⟨k,hk,hx,he⟩ := reduce ph.large D (SiegelSeed.phase d D) (by
    intro c hc hp
    exact SiegelSeed.constant ((phase_continuous d D).comp hc) (fun x ↦ by
      rw [show 4 = 2*2 from rfl,pow_mul,Function.comp_apply,phase_square d D ph hr' (hp x),one_pow])) hg
  rw [he,phase_compact _ D ph hx hk,h k hk hx]

end BMSZ.Theory.SiegelBoundary
