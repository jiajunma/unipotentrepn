import CombUnipotent.Theory.GoodIntegralOscillatorTubeRecognize

/-! # Restricting finite compact sections to polynomial functions -/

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

theorem compact_finite {V : Submodule ℂ L.X} (hV : Simple L V) {v : L.X} (hv : v ∈ V) :
    FiniteFunction (B.compact v) := by
  let l : L.X →ₗ[ℂ] (R.native.K → ℂ) :=
    { toFun := fun w ↦ B.compact w
      map_add' := fun x y ↦ by rw [map_add]; rfl
      map_smul' := fun c x ↦ by rw [map_smul]; rfl }
  have ht := hV.finite
  refine ⟨(B.compact v).continuous,V.map l,Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp ht).map l),?_⟩
  intro k
  exact ⟨_,hV.stable k v hv,funext fun x ↦ SiegelFourier.translate B v x k⟩

theorem of_regular
    (h : ∀ v, FiniteFunction (B.compact v) → ⇑(B.compact v) ∈ e.regular B hc hψ) :
    e.Exhaustive B hc hψ := by
  intro V hV
  obtain ⟨v,hv,hn⟩ := V.ne_bot_iff.mp hV.nonzero
  exact e.recognizes B hc hψ hV hv hn (h v (compact_finite B hV hv))

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
