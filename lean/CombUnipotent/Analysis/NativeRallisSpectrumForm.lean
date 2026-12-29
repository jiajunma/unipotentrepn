import CombUnipotent.Analysis.NativeRallisSpectrumScalar

/-! # The compact metric and the coordinate functionals of a compact type -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {V W : Submodule ℂ Y.X}

open Theory.SiegelBarrier (pair definite adjoint)


theorem countable {n : ℕ} {D : Tube.Picture S n} (B : D.Types) :
    CountableTypes Y := by
  apply (Set.countable_range B.label).mono
  intro V hV
  obtain ⟨x,_,he⟩ := B.classify V hV
  exact ⟨x,he⟩

theorem pair_continuous : Continuous fun v : Y.X × Y.X ↦ pair S v.1 v.2 := by
  have h := (scalar_pair (ScalarAdjoint.barMap S.compact) S.compact).continuous_form R.dk
  exact h.comp ((toBar.continuous.comp continuous_fst).prodMk continuous_snd)

theorem pair_symm (x y : Y.X) : pair S x y = conj (pair S y x) := by
  change (∫ k, conj (S.compact x k) * S.compact y k ∂R.dk) =
    conj (∫ k, conj (S.compact y k) * S.compact x k ∂R.dk)
  rw [← integral_conj]
  simp only [map_mul,starRingEnd_apply,star_star,mul_comm]

variable [FiniteDimensional ℂ V]

set_option maxHeartbeats 600000 in
def testAt (v : Y.X) : Y.X →L[ℂ] ℂ :=
  ⟨pair S v,by
    have hv : Continuous (fun x : Y.X ↦ (v,x)) := continuous_const.prodMk continuous_id
    have hh := (pair_continuous S).comp hv
    exact hh⟩

def pivots (V : Submodule ℂ Y.X) [FiniteDimensional ℂ V] :
    Y.X →L[ℂ] (Fin (finrank ℂ V) → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ testAt S ((finBasis ℂ V) i).val

theorem matched {x y : Y.X} (h : pivots S V x = pivots S V y)
    (v : Y.X) (hv : v ∈ V) : pair S v x = pair S v y := by
  let w : V := ⟨v,hv⟩
  have he := congrArg V.subtype ((finBasis ℂ V).sum_repr w).symm
  change pair S (V.subtype w) x = pair S (V.subtype w) y
  rw [he]
  simp only [map_sum,map_smul,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (_ • ·) (congrFun h i)

theorem pivots_bijective :
    Function.Bijective ((pivots S V).toLinearMap.domRestrict V) := by
  have hi : Function.Injective ((pivots S V).toLinearMap.domRestrict V) := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply definite S
    rw [map_sub,sub_eq_zero]
    exact matched S he _ (V.sub_mem x.prop y.prop)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hi⟩
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
