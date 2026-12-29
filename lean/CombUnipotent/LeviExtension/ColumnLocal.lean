import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Basic

/-! # Polynomial coefficients localized at the chosen inducing parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Columns

open Polynomial

abbrev origin : Ideal ℂ[X] := RingHom.ker (evalRingHom (0 : ℂ))

theorem origin_prime : origin.IsPrime := RingHom.ker_isPrime _

attribute [local instance] origin_prime

abbrev Scalars := Localization.AtPrime origin

abbrev coeffMap := algebraMap ℂ[X] Scalars

def parameter := coeffMap X

theorem unit_at_origin {p : ℂ[X]} (hp : p.eval 0 ≠ 0) : IsUnit (coeffMap p) :=
  IsLocalization.map_units Scalars (⟨p,hp⟩ : origin.primeCompl)

theorem power_times_unit {p : ℂ[X]} (hp : p ≠ 0) :
    ∃ n : ℕ, ∃ u : Scalars, IsUnit u ∧ coeffMap p = parameter ^ n * u := by
  obtain ⟨q,hq,hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  refine ⟨p.rootMultiplicity 0,coeffMap q,unit_at_origin (fun e ↦ hn (dvd_iff_isRoot.mpr e)),?_⟩
  conv_lhs => rw [hq,map_zero,sub_zero,map_mul,map_pow]
  rfl

theorem residue_at_origin (r : Scalars) :
    ∃ (c : ℂ) (t : Scalars), r = algebraMap ℂ Scalars c + parameter * t := by
  obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj origin.primeCompl r
  have hq : q.val.eval 0 ≠ 0 := q.prop
  let c := p.eval 0 / q.val.eval 0
  have h : (X - C (0 : ℂ)) ∣ p - C c * q.val := by
    apply dvd_iff_isRoot.mpr
    rw [IsRoot.def,eval_sub,eval_mul,eval_C,div_mul_cancel₀ _ hq,sub_self]
  obtain ⟨a,ha⟩ := h
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (unit_at_origin hq)
  have hc : coeffMap (C c) = algebraMap ℂ Scalars c := by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] Scalars]
    rfl
  have h₁ : (r - algebraMap ℂ Scalars c) * coeffMap q.val = parameter * coeffMap a := by
    rw [sub_mul,show r * coeffMap q.val = coeffMap p from he,← hc,
      ← map_mul,← map_sub,ha,map_zero,sub_zero,map_mul]
    rfl
  refine ⟨c,coeffMap a * u,?_⟩
  rw [← mul_assoc,← h₁,mul_assoc,hu,mul_one,add_sub_cancel]

end BMSZ.Theory.LeviExtension.Columns
