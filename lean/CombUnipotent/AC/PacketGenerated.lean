import CombUnipotent.AC.PacketObjects

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable {M N P : Pair s}

/-- Lie generation passes to the isomorphic pair. -/
theorem generated_of_same (h : Same M N) (hm : Generated M) : Generated N := by
  classical
  rcases h with ⟨e, he⟩
  rcases hm with ⟨S, hS⟩
  refine ⟨S.image (fun x => e x), ?_⟩
  intro U hSU hUlie
  have hpre : Submodule.comap e.toLinearMap U = ⊤ := by
    apply hS
    · intro x hx
      change e.toLinearMap x ∈ U
      exact hSU (e x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    · intro a x hx
      change e.toLinearMap x ∈ U at hx
      change e.toLinearMap (M.action.D a x) ∈ U
      rw [he.lie a x]
      exact hUlie a (e.toLinearMap x) hx
  apply le_antisymm le_top
  intro y _
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : x ∈ Submodule.comap e.toLinearMap U := by
    rw [hpre]
    simp
  exact hx

end BMSZ.AC.PacketDescent
