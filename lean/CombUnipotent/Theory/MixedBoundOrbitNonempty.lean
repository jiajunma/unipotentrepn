import CombUnipotent.Theory.MixedBoundOrbitSaturation

/-! # The annihilator variety of a nonzero action is nonempty -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
   {C : ClassicalSpace V} {x y : End ℂ V}


variable {S : ClassicalGroup} {R : Type} [Ring R] [Algebra ℂ R]
  {D : Directions S.G R} (v : Realization S D) (I : TwoSidedIdeal R)

theorem nonempty_zeroes (B : Filtered R) (h : (1:R) ∉ I) :
    (zeroes B I).Nonempty := by
  by_contra hf
  obtain ⟨n,hn⟩ := vanish_power B I 1 fun y hy ↦ (hf ⟨y,hy⟩).elim
  rw [one_pow] at hn
  let x : (B.V ^ 0 : Submodule ℂ R) := ⟨1,(identity_term B).prop⟩
  have he : principal B I 0 x = observed B I 1 :=
    congrArg ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ
      (one_smul (Poly B.V) (identity_symbol B)).symm
  have hm := (principal_zero B I 0 x).mp (he.trans hn)
  rw [preceding,Layers.start,Submodule.map_bot,Submodule.mem_bot] at hm
  exact h ((Submodule.Quotient.mk_eq_zero _).mp hm)

theorem variety_nonempty (h : (1:R) ∉ I) : (variety v I).Nonempty := by
  have h' := nonempty_zeroes I (PBW v) h
  rw [support_image v I,Set.image_nonempty] at h'
  exact h'

omit [FiniteDimensional ℂ V] in
theorem zero_projection {U : Set (End ℂ V)} (h : U.Nonempty) : projects U 0 := by
  obtain ⟨x,hx⟩ := h
  refine ⟨Fin.elim0,fun p hp ↦ ?_⟩
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  rw [show z = (fun i : Fin 0 ↦ (Fin.elim0 i : Coordinate V) x) from Subsingleton.elim _ _]
  exact hp x hx

end BMSZ.Theory.MixedBound
