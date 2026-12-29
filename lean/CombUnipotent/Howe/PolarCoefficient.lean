import CombUnipotent.Howe.StepPositive
import CombUnipotent.Analysis.SharpPhase
import CombUnipotent.Analysis.ThetaScalarMatrix
import CombUnipotent.Analysis.PositiveRallis

/-!
# The phase of a smooth coefficient on a polar decomposition

Use the compact subgroup and the lifted positive squares of the actual
group. No choice of section of the metaplectic cover is involved.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical InnerProductSpace
open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.Sharp
open scoped ComplexConjugate

variable {S A : ClassicalGroup} {d : A.CoverData}

def PolarPositive (A : ClassicalGroup) (χ : A.native.K → ℂ) (f : A.G → ℂ) : Prop :=
  ∀ (k : A.native.K) (t : A.G), AxisFactor A.native.defining t →
    ∃ r : ℝ, 0 < r ∧ f (k.val * (t*t)) = χ k * (r : ℂ)

def HasPolar (d : A.CoverData) (X : Theory.Action A.G) (χ : A.native.K → ℂ) : Prop :=
  ∃ (Y : Theory.Action A.G) (J : Pairing X.V Y.V),
    Contragredient d (operators X) (operators Y) J ∧
    ∃ x y, PolarPositive A χ (fun g ↦ J (X.act g x) y)

def MatchesVacuum (Q : SchrödingerPair S A) (χ : A.native.K → ℂ) : Prop :=
  ∀ k, χ k * Q.sourceCharacter k = 1

theorem PolarPositive.nonzero (d : A.CoverData) {χ : A.native.K → ℂ} {f : A.G → ℂ}
    (h : PolarPositive A χ f) (hc : ∀ k, χ k ≠ 0) (g : A.G) : f g ≠ 0 := by
  obtain ⟨k,hk,t,rfl,ht⟩ := axis_factor d.standard g
  obtain ⟨r,hr,he⟩ := h ⟨k,hk⟩ t ht
  rw [he]
  exact mul_ne_zero (hc _) (Complex.ofReal_ne_zero.mpr hr.ne')

theorem HasPolar.nontrivial {χ : A.native.K → ℂ} {X : Theory.Action A.G}
    (h : HasPolar d X χ) (hc : ∀ k, χ k ≠ 0) : Nontrivial X.V := by
  obtain ⟨_,J,_,x,y,h⟩ := h
  refine ⟨X.act 1 x,0,fun hz ↦ (h.nonzero d hc 1) ?_⟩
  rw [hz,map_zero,LinearMap.zero_apply]

theorem character_ne_zero {G : Type} [Group G] (χ : G →* ℂ) (k : G) : χ k ≠ 0 := by
  have h := map_mul χ k k⁻¹
  rw [mul_inv_cancel,map_one] at h
  exact left_ne_zero_of_mul_eq_one h.symm

end BMSZ.Howe.SmoothTower
