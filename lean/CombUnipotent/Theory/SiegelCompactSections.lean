import CombUnipotent.Theory.SiegelCompactPolynomial

/-! # Coordinate multiplication preserves the full compact section model -/

noncomputable section

namespace BMSZ.Theory.SiegelCompact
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

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

variable (E : SiegelWitt.Basis u Q)

variable (S : ScalarSection u ψ L)

theorem continuous (T) : Continuous (fun a ↦ Q.coordinate (E.Z a) T) := by
  have hc : Continuous (native u.sum) := u.C₃.cont.comp continuous_subtypeVal
  have hs := (smooth E u.sum T).continuous.comp (hc.comp continuous_inv)
  simpa only [Function.comp_def,value] using hs

theorem chart {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {w : W → R.native.K}
    (h : Extension.Product {d | Direction d} w) (T) (a : R.native.K) :
    ContDiff ℝ ∞ (fun x ↦ Q.coordinate (E.Z (a*w x)) T) := by
  have hc : Continuous (native u.sum) := u.C₃.cont.comp continuous_subtypeVal
  have he := (h.matrix (R := native u.sum) (fun _ h ↦ line_regular hc h)).2
  have hs := (smooth E u.sum T).comp (he.mul (contDiff_const (c := native u.sum a⁻¹)))
  simp only [Function.comp_def,← map_mul,← mul_inv_rev,value] at hs
  exact hs

theorem product (T) (v : L.X) :
    ∃ w : L.X, ∀ a, S.compact w a = Q.coordinate (E.Z a) T * S.compact v a := by
  let f : C(R.native.K,ℂ) := ⟨fun a ↦ Q.coordinate (E.Z a) T * S.compact v a,
    (continuous E T).mul (S.compact v).continuous⟩
  obtain ⟨hs,he⟩ := (S.full (S.compact v)).mp ⟨v,rfl⟩
  suffices hf : f ∈ Set.range S.compact by
    obtain ⟨w,hw⟩ := hf
    exact ⟨w,fun a ↦ congrFun (congrArg DFunLike.coe hw) a⟩
  apply (S.full _).mpr
  constructor
  · obtain ⟨C,hC⟩ := compact_exists (u := u)
    rw [C.ordinary] at hs ⊢
    exact fun a ↦ (chart E hC T a).mul (hs a)
  intro k a
  change Q.coordinate (E.Z (k.val*a)) T * S.compact v (k.val*a) =
    _ * (Q.coordinate (E.Z a) T * S.compact v a)
  rw [SiegelRotation.invariant,he k,mul_left_comm]

end BMSZ.Theory.SiegelCompact
