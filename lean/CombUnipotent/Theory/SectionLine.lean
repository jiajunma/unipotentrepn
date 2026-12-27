import CombUnipotent.Theory.SectionFrame

/-! # Projection of normalized smooth induction to a scalar inducing character -/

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

/-- The two normalized inductions use the same Levi coordinates.
Only the composite to the real block group needs to split. -/
structure Coordinates (S : Sections A (twist u τ X) Y)
    (R : Sections A (line (τ * χ.comp u)) W) (t : Q →* M) : Prop where
  compatible : ∀ q, τ (S.levi q) = τ (R.levi q)
  source : ∀ q, u (S.levi q) = t q
  target : ∀ q, u (R.levi q) = t q

variable (p : X.V →L[ℂ] ℂ) (hp : ∀ a x, p (X.act a x) = χ a * p x)
    (c : Coordinates S R t)

include hp in
theorem normalized (hv : p v = 1) (A : Decomposition Q dk) (g : G) :
    p (frame A X χ t v g) = 1 := by
  let a := t (A.q g)
  have hn : χ a ≠ 0 := (χ.toHomUnits a).ne_zero
  change p ((χ a)⁻¹ • X.act a v) = 1
  rw [map_smul,hp,hv,smul_eq_mul,mul_one,inv_mul_cancel₀ hn]

include hp c in
theorem projected (y : Y.V) : Covariant R (fun a ↦ p (S.realize y a)) := by
  intro q a
  let r : ℂ := (Real.sqrt (A.δ q) : ℂ)
  change p (S.realize y (q*a)) = r • (line (τ * χ.comp u)).act (R.levi q) (p (S.realize y a))
  rw [S.covariance]
  let x : X.V := S.realize y a
  change p (r • (τ (S.levi q) • X.act (u (S.levi q)) x)) =
      r * ((τ (R.levi q) * χ (u (R.levi q))) * p x)
  rw [map_smul,map_smul,hp,c.compatible,c.source,c.target,smul_eq_mul,smul_eq_mul,mul_assoc]

include hp c in
theorem projection (m : Full S Z) (n : Full R Z) :
    ∃ T : Y.V →L[ℂ] W.V, ∀ y a, R.realize (T y) a = p (S.realize y a) := by
  let L : G → Y.V →L[ℂ] ℂ := fun g ↦ p.comp (value (X := twist u τ X) S g)
  apply n.lift m.complete L
  · exact fun y ↦ (m.smooth y).comp (E := (twist u τ X).V) p
  exact projected p hp c

end Outer
end SmoothInduction

end BMSZ.Theory
