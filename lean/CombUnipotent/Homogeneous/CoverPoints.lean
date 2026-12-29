import CombUnipotent.Homogeneous.CharacterSheet

/-! # All complex points of the classical compact cover -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
variable {χ : coverRing s →ₐ[ℂ] ℂ} {L : Module.End ℂ V}

theorem cover_separates [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) : Separates (coverRing s) := by
  intro g h he
  apply hs.faithful
  apply Prod.ext
  · change s.rep g = s.rep h
    apply LinearEquiv.toLinearMap_injective
    have hv : VectorValue (evalAt (coverRing s) g) (fun x ↦ (s.rep x).toLinearMap)
        (s.rep g).toLinearMap := fun l ↦ ⟨matrix_polynomial s l,rfl⟩
    have hw : VectorValue (evalAt (coverRing s) g) (fun x ↦ (s.rep x).toLinearMap)
        (s.rep h).toLinearMap := by
      rw [he]
      exact fun l ↦ ⟨matrix_polynomial s l,rfl⟩
    exact hv.of_eq hw (fun _ ↦ rfl)
  · exact DFunLike.congr_fun he ⟨_,vacuum_mem s⟩

theorem cover_points [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) :
    AllPoints (coverRing s) := by
  intro ψ
  obtain ⟨g,hg⟩ := character_rep ψ
  let z := ψ ⟨_,vacuum_mem s⟩
  have hz : HasValue ψ (fun u ↦ s.vacuum u) z := ⟨vacuum_mem s,rfl⟩
  obtain ⟨t,ht,hv⟩ := vacuum_lift hs hg hz
  have hvt : HasValue ψ (fun u ↦ s.vacuum u) (s.vacuum t) := hv.symm ▸ hz
  refine ⟨t,at_symbols (r := Stabilizer.coordinates s) ψ t ?_⟩
  rintro (l|b)
  · change HasValue ψ (fun x ↦ l (s.rep x).toLinearMap) (l (s.rep t).toLinearMap)
    rw [ht]
    exact hg l
  · cases b
    · exact inverse_vacuum_value hvt
    · exact hvt

/-- Every character occurs at one and only one covering element. The
central kernel does not disappear even when V is zero. -/
theorem classical_points [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) :
    Function.Bijective (evalAt (coverRing s)) :=
  ⟨cover_separates hs,cover_points hs⟩

end BMSZ.Homogeneous
