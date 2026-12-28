import CombUnipotent.Theory.GoodIntegralOscillatorSmallDParity

/-! # Occurrence of the allowed determinant powers in each real section space -/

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

namespace SmallD

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable (P : SiegelProblem) (hd : P.s = .D) (hk : P.xs.sum = 2)

variable (j : Characters P.s)

abbrev sectionSpace := (P.factors.series j).X

def mode (m : ℤ) (x : sectionSpace P j) : Prop :=
  ∀ a, (P.factors.normalized j).compact x a = character P hd hk a ^ m

def weight (m : ℤ) (x : sectionSpace P j) : Prop :=
  ∀ a : P.R.native.K, (P.factors.series j).τ a.val x = character P hd hk a ^ m • x

theorem exists_mode {m : ℤ} (h : (m+1) % 2 = offset P j % 2) :
    ∃ x, mode P hd hk j m x := by
  let χ := character P hd hk
  let f : C(P.R.native.K,ℂ) := ⟨_,SiegelFourier.cont χ (continuous P hd hk) m⟩
  let B := P.factors.normalized j
  have hf : f ∈ Set.range B.compact := by
    refine (B.full f).mpr ⟨SiegelFourier.smooth χ (continuous P hd hk) m,fun b a ↦ ?_⟩
    let p : (plane P).large := ⟨b.val.val,b.prop⟩
    change χ (b.val * a) ^ m = (plane P).char _ p * χ a ^ m
    rw [map_mul,mul_zpow,(allowed P hd hk j m).mpr h p b.val.prop]
  obtain ⟨x,hx⟩ := hf
  exact ⟨x,fun a ↦ DFunLike.congr_fun hx a⟩

variable {x : sectionSpace P j} {m : ℤ}

theorem eigen (hx : mode P hd hk j m x) : weight P hd hk j m x := by
  intro b
  apply (P.factors.normalized j).inj
  apply ContinuousMap.ext
  intro a
  rw [← Subgroup.subtype_apply,SiegelFourier.translate,hx,map_smul,smul_apply,
    smul_eq_mul,hx,map_mul,mul_zpow,mul_comm]

theorem nonzero (hx : mode P hd hk j m x) : x ≠ 0 := by
  intro he
  have h := hx 1
  simp [he] at h

theorem occurs (hx : weight P hd hk j m x) (hn : x ≠ 0) :
    (m+1) % 2 = offset P j % 2 :=
  (allowed P hd hk j m).mp fun p hp ↦
    SiegelTypes.inducing (P.factors.normalized j)
      (ω := SiegelFourier.power (character P hd hk) m) hx hn p hp

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
