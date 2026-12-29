import CombUnipotent.Homogeneous.VacuumProjection

/-! # Classicality of normalized covers with the genuine half determinant -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  {t : Cover G C} {x : Module.End ℂ V}
  [FiniteDimensional ℂ V]

open Stabilizer Stabilizer.SquareRoot
open Analysis.Symplectic
variable {u : Cover (group C b) C}
  (hu : u.rep = (SquareRoot.cover C b 0).rep)
  (hc : Correction u (SquareRoot.root C b))

include hu hc

theorem covered_classical : AC.ClassicalCover u := by
  refine ⟨covered_sheet hu hc,covered_faithful hu hc,?_⟩
  obtain ⟨n,h⟩ := hc
  by_cases hb : b = .M
  · subst b
    obtain ⟨p,hp⟩ := grade_zpow u (n+n-1)
    refine ⟨p,fun g ↦ ?_⟩
    have hr : SquareRoot.root C .M g ^ 2 = gradeDet C (u.rep g) 1 := by
      rw [hu]
      exact SquareRoot.square _ _ rfl _
    have hn : gradeDet C (u.rep g) 1 ≠ 0 := hr ▸ pow_ne_zero 2 (char_nonzero _ _)
    apply mul_right_cancel₀ (pow_ne_zero 2 (char_nonzero (SquareRoot.root C .M) g))
    rw [← mul_pow,h,hr,hp,← zpow_add_one₀ hn,sub_add_cancel,zpow_add₀ hn,sq]
  obtain ⟨p,hp⟩ := grade_zpow u n
  refine ⟨p^2,fun g ↦ ?_⟩
  rw [map_pow,hp,← h,SquareRoot.trivial C b hb,MonoidHom.one_apply,mul_one]

omit hu hc [FiniteDimensional ℂ V] in
theorem dual_involution (s : Cover G C) : dualCover (dualCover s) = s := by
  have h : (dualCover (dualCover s)).vacuum = s.vacuum := by
    ext i
    change s.vacuum i⁻¹⁻¹ = s.vacuum i
    rw [inv_inv]
  exact congrArg (fun v ↦ Cover.mk s.rep s.compact s.onto v) h

omit hu hc in
theorem classical_of_dual (hs : AC.ClassicalCover (dualCover s)) : AC.ClassicalCover s :=
  dual_involution s ▸ dual_classical hs

end BMSZ.Homogeneous
