import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {N : HC s Y} {p : X →ₗ[ℂ] Y}

/-- Inverse images of a pair of spanning spaces span the source of a surjection. -/
theorem comap_sum (hp : Function.Surjective p) {A C : Submodule ℂ Y} (hac : A ⊔ C = ⊤) :
    A.comap p ⊔ C.comap p = ⊤ := by
  refine le_antisymm le_top ?_
  intro x _
  have hpx : p x ∈ A ⊔ C := by
    rw [hac]
    exact Submodule.mem_top
  rw [Submodule.mem_sup] at hpx
  obtain ⟨a, ha, c, hc, hsum⟩ := hpx
  obtain ⟨z, hz⟩ := hp a
  have hzA : z ∈ A.comap p := by
    change p z ∈ A
    rw [hz]
    exact ha
  have hxzC : x - z ∈ C.comap p := by
    change p (x - z) ∈ C
    rw [map_sub, hz]
    have hdiff : p x - a = c := by
      rw [← hsum]
      abel
    rw [hdiff]
    exact hc
  have hsum' : z + (x - z) = x := by abel
  rw [← hsum']
  exact (A.comap p ⊔ C.comap p).add_mem
    (Submodule.mem_sup_left hzA) (Submodule.mem_sup_right hxzC)

end BMSZ.AC.PositiveQuotient
