import CombUnipotent.Theory.SectionCompactModel
import CombUnipotent.Theory.SectionSurjection

/-! # The scalar compact section lifts without a smooth choice of parabolic factors -/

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
    {D : Set (ℝ → K)}

theorem Spherical.on_compact (hv : Spherical X χ t K v) (A : Decomposition Q dk)
    (k : K) : frame A X χ t v k = v := by
  apply hv.fixed
  have e : (↑(A.q k) : G) = k.val * (A.κ k : G)⁻¹ :=
    eq_mul_inv_iff_mul_eq.mpr (A.factor _)
  rw [e]
  exact K.mul_mem k.property (K.inv_mem (A.κ k).property)

variable (p : X.V →L[ℂ] ℂ) (hp : ∀ a x, p (X.act a x) = χ a * p x)
    (c : Coordinates S R t) (hv : Spherical X χ t K v) (he : p v = 1)

include hp c in
theorem compact_projection (m : CompactSections S D) (n : CompactSections R D) :
    ∃ T : Y.V →L[ℂ] W.V, ∀ y a, R.realize (T y) a = p (S.realize y a) := by
  let L : G → Y.V →L[ℂ] ℂ := fun g ↦ p.comp (value (X := twist u τ X) S g)
  exact n.lift m.complete L (fun y ↦ (m.smooth y).comp (E := (twist u τ X).V) p)
    (projected p hp c)

include c hv in
theorem compact_preimage (m : CompactSections S D) (n : CompactSections R D) :
    ∃ B : W.V →L[ℂ] Y.V, ∀ w g, S.realize (B w) g = preimage R t X v w g := by
  let L : G → W.V →L[ℂ] ℂ := value R
  let u : G → W.V →L[ℂ] X.V := fun g ↦ (L g).smulRight (frame A X χ t v g)
  apply m.lift n.complete u
  · intro w
    change Smooth D (fun k : K ↦ L k w • frame A X χ t v k)
    simp only [hv.on_compact]
    exact (n.smooth w).comp ((ContinuousLinearMap.id ℂ ℂ).smulRight v)
  exact preimage_covariant c hv

include hp c hv he in
theorem compact_split (m : CompactSections S D) (n : CompactSections R D) :
    ∃ (T : Y.V →L[ℂ] W.V) (B : W.V →L[ℂ] Y.V),
      Y.Intertwines W T ∧ (∀ y a, R.realize (T y) a = p (S.realize y a)) ∧
      Function.RightInverse B T := by
  obtain ⟨T,hT⟩ := compact_projection p hp c m n
  obtain ⟨B,hB⟩ := compact_preimage c hv m n
  exact verify p hp he T B hT hB

end Outer
end SmoothInduction

end BMSZ.Theory
