import CombUnipotent.Theory.SiegelColumnsFamily

/-! # The constant function comes from an actual primary section -/

noncomputable section

namespace BMSZ.Theory.SiegelColumns
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator
open SiegelRegular
open SiegelProper

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ}


variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}
    {f g : End ℂ L.X} {C : Components L χ}

variable {S : ScalarSection u ψ L} {m n : ℕ} {Q : Form (Fin m) b}
  {A₀ : Operators C b}


variable (E : SiegelWitt.Basis u Q)

variable (S : ScalarSection u ψ L) {W : Submodule ℂ L.X}

variable {E S} (D : Domain E S C n)
include D

theorem sphere : ∃ v, ∀ a, S.compact v a = 1 := by
  let f := ContinuousMap.const R.native.K (1:ℂ)
  suffices he : f ∈ Set.range S.compact by
    obtain ⟨v,hv⟩ := he
    exact ⟨v,fun a ↦ by rw [hv]; rfl⟩
  apply (S.full _).mpr
  constructor
  · obtain ⟨T,_⟩ := compact_exists (u := u)
    rw [T.ordinary]
    exact fun _ ↦ contDiff_const
  intro k a
  let p : u.frame.native.large := ⟨k.val.val,k.prop⟩
  change (1:ℂ) = u.frame.native.char ψ p * 1
  rw [D.normalized,SiegelRotation.volume E p k.val.prop,one_pow,Complex.ofReal_one,mul_one]

theorem square (k : R.native.K) : χ k ^ 2 = 1 := by
  cases b
  · rw [(D.sheet.ordinary rfl).1,determinant_square]
  rw [D.sheet.quaternion rfl]
  simp

theorem project : ∃ v, ∀ a, S.compact v a = SiegelComponent.mask χ a := by
  obtain ⟨v,hv⟩ := sphere D
  cases b
  · have hc : Continuous (determinant R) := by
      simpa only [← SiegelTranslate.component E] using (SiegelProper.continuous E).matrix_det
    obtain ⟨w,hw⟩ := SiegelComponent.exists_piece S hc v
    exact ⟨w,fun a ↦ by rw [(D.sheet.ordinary rfl).1,hw,hv,mul_one]⟩
  exact ⟨v,fun a ↦ by rw [D.sheet.quaternion rfl,hv,SiegelTranslate.quaternionic]⟩

theorem constant : (1 : H Q → ℂ) ∈ portion E S C.primary := by
  obtain ⟨v,hv⟩ := project D
  refine ⟨v,(D.support v).mpr ?_,?_⟩
  · intro k hk
    rw [hv,SiegelComponent.mask,(sq_eq_one_iff.mp (square D k)).resolve_left hk,add_neg_cancel,
      zero_div]
  ext Y
  change S.compact v (lift E Y) = 1
  rw [hv,SiegelComponent.mask,D.sheet.inside E Y]
  norm_num

end BMSZ.Theory.SiegelColumns
