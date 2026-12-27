import CombUnipotent.Theory.SectionCompactVector

/-! # Induce the compact integral from a real linear principal series -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory
open SmoothInduction SmoothInduction.Outer
namespace GLPrincipal.Data
variable {M : Type} [Group M] [TopologicalSpace M] {B : Subgroup M}
    {χ : M →* ℂ} {X : Action M} (D : Data B χ X)
open GLUnitary (twist line)
open InducedUnitary
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    {Z : Set (ℝ → G)}
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {A : Decomposition Q dk} {t : Q →* M}
    {Y W : Action G} {u : H →* M} {τ : H →* ℂ}
    {S : Sections A (twist u τ X) Y}
    {R : Sections A (line (τ * χ.comp u)) W}

/-- Smoothness of the Iwasawa projection tested on the normalized
action of the inducing representation. The parabolic quotient does
not occur in these conditions. -/
structure Chart (D : Data B χ X) (A : Decomposition Q dk)
    (Z : Set (ℝ → G)) (t : Q →* M) : Prop where
  based : ∀ d ∈ Z, d 0 = 1
  compact : ∀ q : Q, q.val ∈ K → t q ∈ D.model.K
  smooth : ∀ v : X.V, Spherical X χ t K v → Smooth Z (frame A X χ t v)

/-- Smooth outer induction of the explicit compact integral. -/
theorem induced (hf : D.Full) (c : Coordinates S R t) (chart : Chart D A Z t)
    (m : SmoothInduction.Full S Z) (n : SmoothInduction.Full R Z) :
    ∃ (T : Y.V →L[ℂ] W.V) (U : W.V →L[ℂ] Y.V),
      Y.Intertwines W T ∧
      (∀ y a, R.realize (T y) a = D.integral (S.realize y a)) ∧
      Function.RightInverse U T := by
  obtain ⟨v,hv,hk⟩ := D.unit_lift hf
  have hs : Spherical X χ t K v := fun q hq ↦ hk ⟨_,chart.compact q hq⟩
  exact Outer.split D.integral D.integral_act c hs hv chart.based (chart.smooth v hs) m n

theorem induced_quotient (hf : D.Full) (c : Coordinates S R t) (chart : Chart D A Z t)
    (m : SmoothInduction.Full S Z) (n : SmoothInduction.Full R Z) : Y.Quotient W := by
  obtain ⟨T,_,hT,_,hB⟩ := D.induced hf c chart m n
  exact ⟨T,hT,hB.surjective,m.complete.openMap n.complete T hB.surjective⟩

end GLPrincipal.Data

end BMSZ.Theory
