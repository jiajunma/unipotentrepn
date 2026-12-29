import CombUnipotent.Homogeneous.CoverCurve
import CombUnipotent.Analysis.IntegralLeviDatum

/-! # Differentiation and the sheet independence of squares for vacuum-untwisted lines -/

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

omit [FiniteDimensional ℂ V] in
theorem unvacuum_unit (s : Cover G C) (A : isotropy C x →* ℂ) :
    unvacuum s x A 1 = 1 := by
  have h : Central C x (s.rep 1) := by rw [map_one]; exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
  have hu : (⟨s.rep 1,s.compact 1,h⟩ : isotropy C x) = 1 := Subtype.ext (map_one _)
  have he := unvacuum_at A h
  rwa [hu,map_one,map_one,one_mul] at he

omit [FiniteDimensional ℂ V] in
theorem unvacuum_square (hs : AC.ClassicalCover s) (A : isotropy C x →* ℂ)
    {g j : G} (h : s.rep g = s.rep j) :
    unvacuum s x A g ^ 2 = unvacuum s x A j ^ 2 := by
  obtain ⟨P,hP⟩ := hs.square
  by_cases hg : Central C x (s.rep g)
  · have hj : Central C x (s.rep j) := h ▸ hg
    have e : (⟨s.rep g,s.compact g,hg⟩ : isotropy C x) = ⟨s.rep j,s.compact j,hj⟩ :=
      Subtype.ext h
    rw [unvacuum,unvacuum,dite_eq_left hg,dite_eq_left hj,e,div_pow,div_pow,← hP,← hP,h]
  have hj : ¬ Central C x (s.rep j) := h ▸ hg
  rw [unvacuum,unvacuum,dite_eq_right hg,dite_eq_right hj]

theorem unvacuum_differentiable (hs : AC.ClassicalCover s) (ha : Levi.AlgebraicOn A)
    (hk : LiftedCurve s x p k) :
    DifferentiableAt ℂ (fun z ↦ unvacuum s x A (k z)) 0 := by
  obtain ⟨P,hP⟩ := ha
  have he (z) : unvacuum s x A (k z) =
      ev (s.rep (k z)).toLinearMap P / s.vacuum (k z) := by
    rw [unvacuum,dite_eq_left (hk.central z),hP]
  simp_rw [he]
  exact (curve_polynomial hk.toCurve P).div (hk.differentiable hs) (char_nonzero _ _)

end BMSZ.Homogeneous
