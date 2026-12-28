import CombUnipotent.Theory.GoodIntegralOscillatorTubeMirror
import CombUnipotent.Theory.GoodIntegralOscillatorCompactPaired

/-! # Every simple compact space meeting the Laurent algebra has its prescribed label -/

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


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum

namespace GradeBasis
variable (e : GradeBasis R n)
open MvPolynomial
open Pf
variable (B : ScalarSection u ψ L) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

theorem recognizes {V : Submodule ℂ L.X} (hV : Simple L V)
    {v : L.X} (hv : v ∈ V) (hn : v ≠ 0) (hr : ⇑(B.compact v) ∈ e.regular B hc hψ) :
    ∃ x, Antitone x ∧ e.label B hc hψ false x = V := by
  let D := e.picture B hc hψ
  obtain ⟨a,p,hp,rfl⟩ := e.realize_regular B hc hψ hr
  let W := V.comap (D.embed false a) ⊓ skewSpace n
  have hu : Proj.Stable W := fun i j f hf ↦
    ⟨e.rows B hc hψ false a V hV.stable i j _ hf.1,
      Fischer.Skew.Compact.stable n i j _ hf.2⟩
  have hw : W ≠ ⊥ := W.ne_bot_iff.mpr ⟨p,⟨hv,hp⟩,fun h ↦ hn (by rw [h,map_zero])⟩
  obtain ⟨f,hf,hf',χ,hχ⟩ := highest_in hu (show W ≤ skewSpace n from inf_le_right) hw
  obtain ⟨w,h⟩ := repeated hχ hf'
  have hd := Fischer.Skew.Compact.dominant h hf'
  let x : Fin n → ℤ := fun i ↦ w i - a
  have hx : Antitone x := fun _ _ hij ↦ sub_le_sub_right (hd hij) _
  have he : liftWeight x a = w := by funext i; simp [liftWeight,x]
  have hm := e.highest_member B hc hψ (f := f) (a := a) hx (by rw [he]; exact h)
  have hn : D.embed false a f ≠ 0 := fun hz ↦ hf' (e.faithful B hc hψ false a h.skew hz)
  let T := generated L (D.embed false a f)
  have ht : T ≠ ⊥ := T.ne_bot_iff.mpr ⟨_,contains _,hn⟩
  have ht' : Stable L T := stable_generated _
  have hs := e.label_simple B hc hψ false hx
  have hl : T ≤ e.label B hc hψ false x := generated_le hs.stable hm
  have hr : T ≤ V := generated_le hV.stable hf.1
  exact ⟨x,hx,le_antisymm ((hs.simple T hl ht' ht).trans hr)
    ((hV.simple T hr ht' ht).trans hl)⟩

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
