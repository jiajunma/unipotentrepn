import CombUnipotent.Analysis.NativeRallisSpectrumBlock

/-! # Lifting the graded rotations to compact one-parameter subgroups -/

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

open Tube Fischer Fischer.Skew Fischer.Skew.Compact
open scoped Matrix
open Complex (I)
variable {n : ℕ}

namespace Circles
variable (r : Point (Fin n))

open SiegelSeed ClassicalSpace
variable {E : SiegelGraph.Frame u (Point (Fin n))} (h : Tube.Standard E)

include h in
theorem line (hp : R.CoverData) :
    ∃ d : ℝ → R.native.K, Direction d ∧
      ∀ t x, (rep R (d t).val⁻¹).val x = h.diagonal (turn r t) x := by
  choose a ha using fun t ↦ h.lift (turn r t) (turn_unit r t)
  let b (t : ℝ) : R.H := R.native.cover.proj (a t).val
  have he (t x) : (R.matrix.rep (b t)).val x = h.diagonal (turn r t) x := ha t x
  have hc : Continuous b := by
    apply R.matrix.path
    intro x f
    simp only [he]
    exact block_cont r h x f
  have hz : b 0 = 1 := by
    apply R.matrix.rep.injective
    rw [map_one]
    apply Subtype.ext
    ext1 x
    exact (he _ x).trans (block_zero r h x)
  have hm (s t) : b (s+t) = b s * b t := by
    apply R.matrix.rep.injective
    rw [map_mul]
    apply Subtype.ext
    ext1 x
    change _ = (R.matrix.rep (b s)).val ((R.matrix.rep (b t)).val x)
    rw [he,he,he,block_mul]
  obtain ⟨γ,h0,hγ,hcγ,hl⟩ := R.native.cover.lift_line hp.finite b hc hz hm
  have hpγ (t) : rep R (γ t) = rep R (a t).val :=
    congrArg R.matrix.rep (hl t)
  let d (t : ℝ) : R.native.K :=
    ⟨γ t,show (rep R (γ t)).val ∈ R.space.compactGroup by
      rw [hpγ]; exact (a t).prop⟩
  have hd : Direction d :=
    ⟨hcγ.subtype_mk _,Subtype.ext h0,fun s t ↦ Subtype.ext (hγ s t)⟩
  refine ⟨fun t ↦ (d t)⁻¹,⟨hd.cont.inv,by rw [hd.zero,inv_one],?_⟩,?_⟩
  · intro s t
    rw [add_comm,hd.add,mul_inv_rev]
  intro t x
  change (rep R ((γ t)⁻¹)⁻¹).val x = _
  rw [inv_inv,hpγ,ha]

end Circles
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
