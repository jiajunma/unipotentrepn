import CombUnipotent.Theory.SiegelDistributionInvariant

/-! # The scalar multiplier on the whole stabilizer -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open ClassicalSpace SiegelSeed CompactFrame
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : Frame R.space} {k : K n} (a : Aligned D d.D₀.howe d.D₀.basis k)

def gain (d : ClassicalGroup.Diagram S A U R l m n) (k : K n) (g : R.G) :=
  amp k (d.ambient.atPoint (g,1))

theorem gain_one : gain d k 1 = 1 := by
  rw [gain,amp,show ((1:R.G),(1:S.G)) = 1 from rfl,d.ambient.one,div_self (detects _)]

variable {g : R.G} (hg : Keeps D.X (rep R g))
include a hg

theorem applies (v : Model n) :
    evaluation k ((d.ambient.atPoint (g,1)).op v) = gain d k g * evaluation k v :=
  eigen k _ _ (vertical a hg _) (implemented d k g 1) v

theorem gain_mul (t : R.G) : gain d k (g*t) = gain d k g * gain d k t := by
  rw [gain,amp,show (g*t,(1:S.G)) = (g,1) * (t,1) by simp,d.ambient.mul,applies a hg,
    mul_div_assoc]
  rfl

theorem gain_inv : gain d k g * gain d k g⁻¹ = 1 := by
  rw [← gain_mul a hg,mul_inv_cancel,gain_one]

theorem gain_slice : gain d k (slice D g) = gain d k g := by
  let t := lifted (D.dilate (Real.log 2 / 4))
  have ht : Keeps D.X (rep R t) := by
    unfold t
    rw [over]
    exact (D.dilate_keeps _).mul (D.dilate_keeps _)
  have ht' : Keeps D.X (rep R t⁻¹) := by rw [map_inv]; exact ht.inv
  have hg' : Keeps D.X (rep R g⁻¹) := by rw [map_inv]; exact hg.inv
  change gain d k (g * t * g⁻¹ * t⁻¹ * g) = _
  simp only [mul_assoc]
  rw [gain_mul a hg,gain_mul a ht,gain_mul a hg',gain_mul a ht']
  calc
    _ = (gain d k g * gain d k g⁻¹) * (gain d k t * gain d k t⁻¹) * gain d k g := by ring
    _ = _ := by rw [gain_inv a hg,gain_inv a ht,one_mul,one_mul]

theorem gain_norm :
    ‖gain d k g‖ = Real.sqrt (‖LinearMap.det (D.block hg)‖ ^ S.sig.dim) := by
  have hs : finrank ℂ S.V = S.sig.dim := by
    rw [← S.space.gradingSignature_sum,S.native.matched.signature]
    rfl
  rw [← hs]
  exact (amp_norm k _ _ (vertical a hg _) (implemented d k g 1)).trans
    (congrArg Real.sqrt (modulus a hg (rep S 1)))

end BMSZ.Theory.SiegelDistribution
