import CombUnipotent.Analysis.ActualExtensionHaar
import CombUnipotent.Analysis.RadialPolynomialGeometry
import CombUnipotent.Analysis.AveragedFamily

/-!
# Continuous radial controls for Definition 6.5

The witness on the group need neither be measurable nor factor through
the Cartan coordinates. The replacement keeps the exponent and both seminorms.
-/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory

variable {n : ℕ} {c b ν μ : ℝ} {Ξ J W : Coord n → ℝ}
  {G σ : Type*} {t : G → Coord n} {f : G → ℝ}

theorem Input.regularize (X : Input c b ν μ Ξ J W) :
    ∃ U : Coord n → ℝ, Continuous U ∧ (∀ r, 0 < U r) ∧
      (∀ r, W r ≤ U r) ∧ Nonempty (Input c b ν μ Ξ J U) := by
  obtain ⟨U,hc,hp,h,hU⟩ := ActualExtension.regularize X.hc.le X.H X.bounded
  exact ⟨U,hc,hp,h,⟨X.hc,X.H,X.jac,fun r ↦ (hp r).le,hU⟩⟩

namespace RadialPolynomial

/-- The polynomial witness is bi-invariant. The function it dominates is arbitrary. -/
def BoundedOn (d : Geometry t σ) (c μ : ℝ) (Ξ : Coord n → ℝ) (f : G → ℝ) : Prop :=
  ∃ p : G → ℝ, Radial t p ∧ PolynomialOn d p ∧ (∀ g, 0 < p g) ∧
    ∀ g, f g ≤ p g * psi c (t g) ^ μ * Ξ (t g)

variable {d : Geometry t σ}

/-- No regularity of the control or the spherical function is needed. -/
theorem standard_iff (d : Geometry t σ) (hc : 0 < c) (H : HC (c/2) b ν Ξ) (f : G → ℝ) :
    BoundedOn d c μ Ξ f ↔ ∃ U : Coord n → ℝ, Continuous U ∧ (∀ r, 0 < U r) ∧
      IsBounded c μ Ξ U ∧ ∀ g, f g ≤ U (t g) := by
  unfold BoundedOn
  rw [definition_6_5 d (fun r ↦ (H.pos r).le) f]
  constructor
  · rintro ⟨W,hW,h⟩
    obtain ⟨U,hu,hp,h₁,hU⟩ := ActualExtension.regularize hc.le H hW
    exact ⟨U,hu,hp,hU,fun g ↦ (h g).trans (h₁ _)⟩
  · rintro ⟨U,_,_,hU,h⟩
    exact ⟨U,hU,h⟩

theorem BoundedOn.standard [MeasurableSpace G] (h : BoundedOn d c μ Ξ f)
    (hc : 0 < c) (H : HC (c/2) b ν Ξ) (D : Density (c/2) b ν J) (ht : Measurable t) :
    ∃ U : Coord n → ℝ, Continuous U ∧ (∀ r, 0 < U r) ∧ Measurable (U ∘ t) ∧
      (∀ g, f g ≤ U (t g)) ∧ BoundedOn d c μ Ξ (U ∘ t) ∧
      Nonempty (Input c b ν μ Ξ J U) := by
  obtain ⟨U,hu,hp,hU,h⟩ := (standard_iff d hc H f).mp h
  exact ⟨U,hu,hp,hu.measurable.comp ht,h,
    (standard_iff d hc H _).mpr ⟨U,hu,hp,hU,fun _ ↦ le_rfl⟩,
    ⟨hc,H,D,fun r ↦ (hp r).le,hU⟩⟩

end RadialPolynomial

variable {E U : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [MeasurableSpace G]
  {A : G → Pairing E U}

/-- The seminorms are unchanged by enlarging a scalar weight. -/
def Controlled.mono {a u : G → ℝ} (P : Controlled A a) (h : ∀ g, a g ≤ u g) :
    Controlled A u where
  p := P.p
  r := P.r
  hp := P.hp
  hr := P.hr
  nonneg g := (P.nonneg g).trans (h g)
  bound g x y := (P.bound g x y).trans (mul_le_mul_of_nonneg_left (h g)
    (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
  meas := P.meas

end BMSZ.Analysis
