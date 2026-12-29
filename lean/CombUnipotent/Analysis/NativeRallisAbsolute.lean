import CombUnipotent.Analysis.NativeRallisTriangular
import CombUnipotent.Theory.SiegelSplitPlane

/-!
# Absolute values of normalized induction on the compact picture

The estimate only uses (6.5) and the value of a section on a product of
a parabolic element and a compact element. It also applies to continuous
functions satisfying the transformation law.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit RootDensity BMSZ.Analysis.Positive
open MeasureTheory QuotientDual Topology
open OpenCell OpenCell.Compact OpenCell.Compact.Wallach OpenCell.Induction
open BMSZ.Analysis.Polar.Lie
open scoped Classical ENNReal
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace SplitPlane
open NativePlane
variable {R : ClassicalGroup} (D : SiegelSeed.Frame R.space)

variable (P : SiegelLength.Plane R) {χ : P.P →* ℂ} {ν : ℝ}

def exponentOn (χ : P.P →* ℂ) (ν : ℝ) : Prop :=
  ∀ t, ‖χ t‖ = ‖P.det t‖ ^ ν

def fromCompact (χ : P.P →* ℂ) (f : R.G → ℂ) (x : C(R.native.K,ℂ)) : Prop :=
  ∀ (t : P.P) (k : R.native.K),
    f (t.val * k.val) = ((‖P.det t‖ ^ power R.sig : ℝ) : ℂ) * χ t * x k

variable {P} (r : Alignment P.frame) (e : exponentOn P χ ν)
  {f : R.G → ℂ} {x : C(R.native.K,ℂ)} (h : fromCompact P χ f x)

include h e in
theorem absolute_pk (t : P.P) (k : R.native.K) :
    ‖f (t.val * k.val)‖ ≤ ‖P.det t‖ ^ (power R.sig + ν) * ‖x‖ := by
  have hp : 0 < ‖P.det t‖ := norm_pos_iff.mpr ((Group.isUnit t).map P.det).ne_zero
  rw [h,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp _),
    e,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) (by positivity)

include r h e in
theorem absolute_iwasawa (g : R.G) (k : R.native.K) :
    ‖f ((r.u:R.G)⁻¹ * g * k)‖ ≤ density R ν (R.native.cover.proj g) * ‖x‖ := by
  let I := R.native.model.iwasawa
  let y := R.native.cover.proj g
  obtain ⟨v,hv⟩ := R.native.cover.onto (I.κ y)
  let a := g * v⁻¹
  have ha : R.native.cover.proj a = I.β y := by
    rw [show a = g * v⁻¹ from rfl,map_mul,map_inv,hv]
    exact (eq_mul_inv_iff_mul_eq.mpr (I.reconstruct y)).symm
  let w : R.native.K := ⟨v,show R.native.cover.proj v ∈ R.matrix.compact from
    hv.symm ▸ (I.κ y).prop⟩
  let t : P.P := ⟨_,(P.stabilizes _).mpr (r.conjugate ha)⟩
  have he : P.det t = (Real.exp (R.sig.kind.mult * ∑ i, (minimal R).H (I.β y) i) : ℂ) :=
    (P.determinant t).symm.trans (r.triangular_det ha)
  have hg : (r.u:R.G)⁻¹*g*k = (t:R.G) * ↑(r.u⁻¹*w*k) := by simp [t,a,w,mul_assoc]
  rw [hg]
  refine (absolute_pk e h t _).trans_eq ?_
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_mul]
  unfold density hcoord degree
  congr 2
  change (R.sig.kind.mult * ∑ i, (minimal R).H (I.β y) i) * _ =
    _ * ∑ i, (minimal R).H (I.β y) i
  ring

end SplitPlane
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
