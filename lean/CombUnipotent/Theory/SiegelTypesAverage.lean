import CombUnipotent.Theory.SiegelTypesTarget

/-! # Lifting a compact character while fixing the compact source -/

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

theorem commuting (g : R.G) (u : S.G) (x : Model n) :
    twisted d χ g (Symplectic.source d.ambient u x) =
    Symplectic.source d.ambient u (twisted d χ g x) := by
  change χ.val g • (Symplectic.target d.ambient).act g (Symplectic.source d.ambient u x) =
    Symplectic.source d.ambient u (χ.val g • (Symplectic.target d.ambient).act g x)
  rw [map_smul,commutes]

variable {z : StarExact.Full (Symplectic.source d.ambient)} (hz : z ≠ 0)
  (he : ∀ a : R.native.K, χ.val a.val • trivialAction d.ambient a.val z = ω a • z)
include ho hz he

theorem lift :
    ∃ v : Model n, v ≠ 0 ∧
      (∀ u : S.native.K, Symplectic.source d.ambient u.val v = v) ∧
      ∀ a : R.native.K, twisted d χ a.val v = ω a • v := by
  obtain ⟨w,hn,hw⟩ := target d χ ω ho hz he
  let T := fun a : S.native.K ↦ Symplectic.source d.ambient a.val
  have ht (x : Model n) : Continuous fun a ↦ T a x :=
    (d.ambient.strong x).comp (continuous_const.prodMk continuous_subtypeVal)
  have hm (a b : S.native.K) (x : Model n) : T a (T b x) = T (a*b) x := by
    change (d.ambient.atPoint (1,a.val)).op ((d.ambient.atPoint (1,b.val)).op x) =
      (d.ambient.atPoint (1,a.val*b.val)).op x
    rw [← d.ambient.mul]
    simp
  obtain ⟨v,hv,hr⟩ := SiegelRankOne.fixed_mean (R := S) T ht hm w
  refine ⟨v,?_,hv,fun a ↦ ?_⟩
  · intro h
    apply hn
    apply SiegelRankOne.constant_zero (R := S)
    intro φ
    simpa only [ContinuousLinearMap.comp_apply,T,quotient_source,h,map_zero] using
      hr (φ.comp (quotient d))
  let A := twisted d χ a.val
  let B := ω a • ContinuousLinearMap.id ℂ (Model n)
  have hc (t : S.native.K) : A (T t w) = B (T t w) := by
    change twisted d χ a.val (Symplectic.source d.ambient t.val w) =
      ω a • Symplectic.source d.ambient t.val w
    rw [commuting,hw,map_smul]
  apply Frechet.Represents.unique (μ := S.dk) (f := fun t ↦ B (T t w))
  · intro φ
    simpa only [ContinuousLinearMap.comp_apply,hc] using hr (φ.comp A)
  intro φ
  exact hr (φ.comp B)

end BMSZ.Theory.SiegelTypes
