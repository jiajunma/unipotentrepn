import CombUnipotent.Theory.SectionCompactQuotient
import CombUnipotent.Theory.SectionCompactVector

/-! # Induce the real GL integral in compact sections -/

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
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {A : Decomposition Q dk} {t : Q →* M}
    {Y W : Action G} {u : H →* M} {τ : H →* ℂ}
    {S : Sections A (twist u τ X) Y}
    {R : Sections A (line (τ * χ.comp u)) W}

    {E : Set (ℝ → K)}

/-- Induce the compact integral on an arbitrary normalized parabolic
using only the image of the compact intersection. -/
theorem compact (hf : D.Full) (c : Coordinates S R t)
    (hk : ∀ q : Q, q.val ∈ K → t q ∈ D.model.K)
    (m : CompactSections S E) (n : CompactSections R E) : Y.Quotient W := by
  obtain ⟨v,hv,hk'⟩ := D.unit_lift hf
  have hs : Spherical X χ t K v := fun q hq ↦ hk' ⟨_,hk q hq⟩
  obtain ⟨T,_,hT,_,hB⟩ := compact_split D.integral D.integral_act c hs hv m n
  exact ⟨T,hT,hB.surjective,m.complete.openMap n.complete T hB.surjective⟩

end GLPrincipal.Data

end BMSZ.Theory
