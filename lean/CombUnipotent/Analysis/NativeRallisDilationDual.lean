import CombUnipotent.Analysis.NativeRallisDilationPoint
import CombUnipotent.Analysis.NativeRallisDilationCharacter

/-! # Compact finite sections and their reciprocal on the doubled group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]

open OscillatorChoice.Rallis
open Tube (FiniteFunction)
variable {ψ : u.frame.native.large →* ℂ} {Y Y' : Sections R}

open Diagonal.Forms
open scoped ComplexConjugate

def restricted (ψ : u.frame.native.large →* ℂ) : wall u →* ℂ :=
  Extension.restriction R.native.K.subtype (u.frame.native.char ψ)

theorem restricted_unit (hc : Continuous ψ) (m : wall u) : ‖restricted ψ m‖ = 1 :=
  Extension.on_compact u.frame.native.closed_large continuous_subtypeVal
    (u.frame.native.char_cont hc) m

theorem restricted_mul (hc : Continuous ψ) (m : wall u) :
    restricted ψ m * restricted (reciprocal ψ) m = 1 := by
  have he : restricted (reciprocal ψ) m = conj (restricted ψ m) :=
    Directional.compact_reciprocal hc m
  rw [he,Complex.mul_conj,Complex.normSq_eq_norm_sq,restricted_unit hc]
  norm_num

theorem restricted_inv (hc : Continuous ψ) (m : wall u) :
    restricted (reciprocal ψ) m = restricted ψ m⁻¹ := by
  apply mul_left_cancel₀ ((Group.isUnit m).map (restricted ψ)).ne_zero
  rw [restricted_mul hc,← map_mul,mul_inv_cancel,map_one]

theorem compact_point (hc : Continuous ψ) :
    ∃ f : C(R.native.K,ℂ), FiniteFunction f ∧ Covariant (restricted ψ) f ∧ f 1 = 1 := by
  have hs : IsClosed (wall u : Set R.native.K) :=
    u.frame.native.closed_large.preimage continuous_subtypeVal
  have : CompactSpace (wall u) := isCompact_iff_compactSpace.mp hs.isCompact
  have h : Continuous (restricted ψ) :=
    (u.frame.native.char_cont hc).comp
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
  exact StarExact.Dilation.point (Measure.haar (G := wall u)).inv h

variable (B : ScalarSection u ψ Y) (B' : ScalarSection u (reciprocal ψ) Y')

theorem covariant (y : Y.X) : Covariant (restricted ψ) (B.compact y) :=
  ((B.full _).mp ⟨y,rfl⟩).2

theorem reciprocal_point (hc : Continuous ψ) :
    ∃ y : Y'.X, B'.compact y 1 = 1 := by
  obtain ⟨b,hb,h,he⟩ := compact_point (u := u)
    (ψ := reciprocal ψ) (hc.comp continuous_inv)
  have hm : b ∈ Set.range B'.compact := (B'.full _).mpr
    ⟨FineSections.smooth hb.finite (fun _ h ↦ h),h⟩
  obtain ⟨y,rfl⟩ := hm
  exact ⟨y,he⟩

theorem dual_on_wall (hψ : u.frame.native.Natural ψ) {b : Y'.X}
    (hb : B'.compact b 1 = 1) (m : wall u) : (B'.compact b m.val)^4 = 1 := by
  have he := covariant B' b m 1
  rw [hb,mul_one,mul_one] at he
  have hf : Fourth (restricted (reciprocal ψ) m) :=
    power_dual hψ (R.native.K.subtype.subgroupComap u.frame.native.large m)
  unfold Fourth at hf
  rw [he,hf,restricted_unit (ψ := reciprocal ψ) (hψ.continuous.comp continuous_inv),Complex.ofReal_one,one_pow]

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
