import CombUnipotent.AC.ReesRankMap
import CombUnipotent.Analysis.IntegralGoodFibre

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open scoped Classical

variable {R : Type} [CommRing R] {J : Type} [Fintype J]
    (M : J → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    (I : Ideal R)

/-- Ideal multiplication commutes with a finite product of modules. -/
theorem multiple_product : multiple (∀ j, M j) I = Submodule.pi Set.univ (fun j => multiple (M j) I) := by
  classical
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [Submodule.mem_pi]
    intro j hj
    exact multiple_map_le I (LinearMap.proj (φ := M) j) ⟨x, hx, rfl⟩
  · intro x hx
    have hx' : ∀ j, x j ∈ multiple (M j) I := by
      intro j
      exact (Submodule.mem_pi.mp hx) j (Set.mem_univ j)
    have hsum : (∑ j : J, LinearMap.single R M j (x j)) ∈
        multiple (∀ j, M j) I := by
      apply Submodule.sum_mem
      intro j hj
      exact multiple_map_le I (LinearMap.single R M j) ⟨x j, hx' j, rfl⟩
    have hxeq : (∑ j : J, LinearMap.single R M j (x j)) = x := by
      ext j
      simp
    rwa [hxeq] at hsum

end BMSZ.AC.Rees
