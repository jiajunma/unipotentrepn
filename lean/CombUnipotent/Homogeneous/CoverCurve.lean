import CombUnipotent.Homogeneous.CurvePolynomial
import CombUnipotent.Homogeneous.SquareAtOne

/-! # Curves through the identity on both classical covers -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable [FiniteDimensional ℂ V] {x p : Module.End ℂ V} {k : ℂ → G}

/-- Include continuity on the chosen sheet when we differentiate on the cover. -/
structure LiftedCurve (s : Cover G C) (x p : Module.End ℂ V) (k : ℂ → G) : Prop
    extends Curve s x p k where
  branch : ContinuousAt (fun z ↦ s.vacuum (k z)) 0

theorem LiftedCurve.differentiable (h : LiftedCurve s x p k) (hs : AC.ClassicalCover s) :
    DifferentiableAt ℂ (fun z ↦ s.vacuum (k z)) 0 :=
  ((derivative_square_iff (by rw [h.origin,map_one]) h.branch _).mp
    (curve_vacuum_square hs h.toCurve).hasDerivAt).differentiableAt

theorem lift_curve (hs : AC.ClassicalCover s) (h : Curve s x p k) :
    ∃ l : ℂ → G, LiftedCurve s x p l ∧ ∀ z, s.rep (l z) = s.rep (k z) := by
  rcases hs.sheets with ⟨P,hP⟩|⟨c,hc,hv,-,-⟩
  · refine ⟨k,⟨h,?_⟩,fun _ ↦ rfl⟩
    simp_rw [← hP]
    exact (curve_polynomial h P).continuousAt
  let l (z : ℂ) := if 0 ≤ (s.vacuum (k z)).re then k z else c * k z
  have he (z : ℂ) : s.rep (l z) = s.rep (k z) := by
    unfold l
    split
    · rfl
    rw [map_mul,hc,one_mul]
  have h₀ : l 0 = 1 := by simp [l,h.origin]
  have hl : Curve s x p l := by
    refine ⟨h₀,fun z ↦ ?_,fun v φ ↦ ?_⟩
    · rw [he]
      exact h.central z
    simp_rw [he]
    exact h.velocity v φ
  refine ⟨l,⟨hl,continuous_of_square (by rw [h₀,map_one]) ?_
    (curve_vacuum_square hs hl).continuousAt⟩,he⟩
  intro z
  unfold l
  split
  · assumption
  next hz =>
    rw [map_mul,hv,neg_one_mul,Complex.neg_re]
    exact neg_nonneg.mpr (le_of_not_ge hz)

theorem lifted_curve_exists (hs : AC.ClassicalCover s) (hp : p ∈ central C x) :
    ∃ k, LiftedCurve s x p k := by
  obtain ⟨k,hk⟩ := curve_exists s hp
  obtain ⟨l,hl,-⟩ := lift_curve hs hk
  exact ⟨l,hl⟩

end BMSZ.Homogeneous
