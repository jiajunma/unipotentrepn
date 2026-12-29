import CombUnipotent.Homogeneous.CoverLine

/-! # The half-trace condition on a character and the matrix square test -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable [FiniteDimensional ℂ V] {x p : Module.End ℂ V} {k : ℂ → G}
variable {A : isotropy C x →* ℂ}

/-- Definition 4.2 in dimension one, with the actual derivative on the cover. -/
def HalfCharacter (s : Cover G C) (x : Module.End ℂ V) (χ : G → ℂ) : Prop :=
  ∀ p ∈ central C x, ∀ k, LiftedCurve s x p k →
    HasDerivAt (fun z ↦ χ (k z)) (tr (ad p) (central C x) / 2) 0

theorem half_trace_iff_square (hs : AC.ClassicalCover s) (ha : Levi.AlgebraicOn A) :
    HalfCharacter s x (unvacuum s x A) ↔ SquareCondition s x (unvacuum s x A) := by
  have he {q : Module.End ℂ V} {l : ℂ → G} (h : LiftedCurve s x q l) (a : ℂ) :
      HasDerivAt (fun z ↦ unvacuum s x A (l z) ^ 2) a 0 ↔
        HasDerivAt (fun z ↦ unvacuum s x A (l z)) (a / 2) 0 :=
    derivative_square_iff (by rw [h.origin,unvacuum_unit])
      (unvacuum_differentiable hs ha h).continuousAt a
  constructor
  · intro h q hq l hl
    obtain ⟨j,hj,hp⟩ := lift_curve hs hl
    have hi (z) := unvacuum_square hs A (hp z)
    simp_rw [← hi]
    exact (he hj _).mpr (h q hq j hj)
  intro h q hq l hl
  exact (he hl _).mp (h q hq l hl.toCurve)

theorem half_character (hs : AC.ClassicalCover s) (e : Cycle.Datum s x) :
    HalfCharacter s x e.action :=
  (half_trace_iff_square hs e.polynomial).mpr e.square

end BMSZ.Homogeneous
