import CombUnipotent.Theory.SectionPreimage

/-! # A split continuous surjection on the outer normalized inductions -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory
open Analysis.OpenCell.Compact.Extension (order)

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]
    [TopologicalSpace G] {Z : Set (ℝ → G)}
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {A : Decomposition Q dk} {X : Action M}
    {χ : M →* ℂ} {t : Q →* M} {v : X.V}

open GLUnitary (twist line)
namespace Outer
variable {Y W : Action G} {u : H →* M} {τ : H →* ℂ}
    {S : Sections A (twist u τ X) Y}
    {R : Sections A (line (τ * χ.comp u)) W}

variable (p : X.V →L[ℂ] ℂ) (hp : ∀ a x, p (X.act a x) = χ a * p x)
    (c : Coordinates S R t) (hv : Spherical X χ t K v) (he : p v = 1)
    (h₀ : ∀ d ∈ Z, d 0 = 1) (hs : Smooth Z (frame A X χ t v))

include c hv h₀ hs in
theorem preimage_lift (m : Full S Z) (n : Full R Z) :
    ∃ B : W.V →L[ℂ] Y.V, ∀ w g, S.realize (B w) g = preimage R t X v w g := by
  let L : G → W.V →L[ℂ] ℂ := value R
  let u : G → W.V →L[ℂ] X.V := fun g ↦ (L g).smulRight (frame A X χ t v g)
  apply m.lift n.complete u
  · intro w
    exact hs.times h₀ (f := fun a ↦ L a w) (n.smooth w)
  exact preimage_covariant c hv

include hp he in
theorem verify (T : Y.V →L[ℂ] W.V) (B : W.V →L[ℂ] Y.V)
    (hT : ∀ y a, R.realize (T y) a = p (S.realize y a))
    (hB : ∀ w a, S.realize (B w) a = preimage R t X v w a) :
    ∃ (T : Y.V →L[ℂ] W.V) (B : W.V →L[ℂ] Y.V),
      Y.Intertwines W T ∧ (∀ y a, R.realize (T y) a = p (S.realize y a)) ∧
      Function.RightInverse B T := by
  refine ⟨T,B,?_,hT,?_⟩
  · intro g y
    apply same R
    intro a
    rw [hT,R.translate,S.translate,hT]
  intro w
  apply same R
  intro a
  rw [hT,hB]
  let z : ℂ := R.realize w a
  change p (z • frame A X χ t v a) = z
  rw [map_smul,normalized p hp he,smul_eq_mul,mul_one]

include hp c hv he h₀ hs in
/-- For a fixed compact lift of one, pointwise induction of the
projection admits a continuous linear right inverse. -/
theorem split (m : Full S Z) (n : Full R Z) :
    ∃ (T : Y.V →L[ℂ] W.V) (B : W.V →L[ℂ] Y.V),
      Y.Intertwines W T ∧ (∀ y a, R.realize (T y) a = p (S.realize y a)) ∧
      Function.RightInverse B T := by
  obtain ⟨T,hT⟩ := projection p hp c m n
  obtain ⟨B,hB⟩ := preimage_lift c hv h₀ hs m n
  exact verify p hp he T B hT hB

include hp c hv he h₀ hs in
theorem quotient (m : Full S Z) (n : Full R Z) : Y.Quotient W := by
  obtain ⟨T,B,hT,_,hB⟩ := split p hp c hv he h₀ hs m n
  exact ⟨T,hT,hB.surjective,m.complete.openMap n.complete T hB.surjective⟩

end Outer
end SmoothInduction

end BMSZ.Theory
