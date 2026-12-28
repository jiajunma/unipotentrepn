import CombUnipotent.Theory.SiegelTypesTests

/-! # A compact character in the quotient comes from the original Schwartz vectors -/

noncomputable section

namespace BMSZ.Theory.SiegelTypes
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {S A U R : ClassicalGroup} {l m n : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) (χ : UnitaryCharacter R.G)
  (ω : R.native.K →* ℂ) (ho : Continuous ω)

abbrev quotient := StarExact.proj (Symplectic.source d.ambient)

theorem quotient_twist (a : R.G) (v : Model n) :
    quotient d (twisted d χ a v) =
      χ.val a • trivialAction d.ambient a (quotient d v) :=
  map_smul (quotient d) (χ.val a) _

theorem quotient_source (u : S.G) (v : Model n) :
    quotient d (Symplectic.source d.ambient u v) = quotient d v := by
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u,v,rfl⟩)

variable {z : StarExact.Full (Symplectic.source d.ambient)} (hz : z ≠ 0)
  (he : ∀ a : R.native.K, χ.val a.val • trivialAction d.ambient a.val z = ω a • z)

include ho hz he in
theorem target :
    ∃ v : Model n, quotient d v ≠ 0 ∧
      ∀ a : R.native.K, twisted d χ a.val v = ω a • v := by
  obtain ⟨v,hv⟩ := (relations (Symplectic.source d.ambient)).mkQ_surjective z
  change quotient d v = z at hv
  let T := fun a : R.native.K ↦ (ω a)⁻¹ • twisted d χ a.val
  have ht (w : Model n) : Continuous fun a ↦ T a w :=
    (ho.inv₀ (SiegelFourier.nonzero _)).smul
      ((strong d χ w).comp continuous_subtypeVal)
  have hm (a b : R.native.K) (w : Model n) : T a (T b w) = T (a*b) w := by
    change (ω a)⁻¹ • twisted d χ a.val ((ω b)⁻¹ • twisted d χ b.val w) =
      (ω (a*b))⁻¹ • twisted d χ (a*b).val w
    rw [map_smul,smul_smul,Subgroup.coe_mul,map_mul,map_mul,mul_inv_rev,mul_comm]
    rfl
  obtain ⟨w,hw,hr⟩ := SiegelRankOne.fixed_mean (R := R) T ht hm v
  refine ⟨w,?_,fun a ↦ ?_⟩
  · have hp (a : R.native.K) : quotient d (T a v) = z := by
      change quotient d ((ω a)⁻¹ • twisted d χ a.val v) = z
      rw [map_smul,quotient_twist,hv,he,inv_smul_smul₀ (SiegelFourier.nonzero _ _)]
    intro h
    apply hz
    apply SiegelRankOne.constant_zero (R := R)
    intro φ
    simpa only [ContinuousLinearMap.comp_apply,hp,h] using hr (φ.comp (quotient d))
  have h := congrArg (fun x ↦ ω a • x) (hw a)
  change ω a • ((ω a)⁻¹ • twisted d χ a.val w) = _ at h
  rwa [smul_inv_smul₀ (SiegelFourier.nonzero _ _)] at h

end BMSZ.Theory.SiegelTypes
