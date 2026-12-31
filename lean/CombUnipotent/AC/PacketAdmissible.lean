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

/-- An isomorphism preserves all finite compact multiplicities. -/
theorem admissible_of_same (h : Same M N) (hm : Admissible M) : Admissible N := by
  classical
  obtain ⟨e, he⟩ := h
  have hcompact : ∀ g y, e (M.action.K g y) = N.action.K g (e y) := fun g y => he.compact g y
  intro W instAdd instMod instFD t
  haveI hSfin : FiniteDimensional ℂ
      (Submodule.span ℂ {f : W →ₗ[ℂ] M.E | ∀ g x, f (t g x) = M.action.K g (f x)}) := hm W t
  let F : (Submodule.span ℂ {f : W →ₗ[ℂ] M.E | ∀ g x, f (t g x) = M.action.K g (f x)}) →ₗ[ℂ]
      (W →ₗ[ℂ] N.E) :=
    { toFun := fun g => e.toLinearMap.comp g.1
      map_add' := by
        intro g₁ g₂
        ext x
        simp
      map_smul' := by
        intro c g₁
        ext x
        simp }
  haveI hRfin : FiniteDimensional ℂ (LinearMap.range F) := by
    first
    | exact LinearMap.finiteDimensional_range F
    | infer_instance
  have hle : Submodule.span ℂ {f : W →ₗ[ℂ] N.E | ∀ g x, f (t g x) = N.action.K g (f x)} ≤
      LinearMap.range F := by
    apply Submodule.span_le.mpr
    intro f hf
    have hf' : ∀ g x, f (t g x) = N.action.K g (f x) := hf
    have hg0 : e.symm.toLinearMap.comp f ∈
        Submodule.span ℂ {u : W →ₗ[ℂ] M.E | ∀ g x, u (t g x) = M.action.K g (u x)} := by
      apply Submodule.subset_span
      intro g x
      change e.symm (f (t g x)) = M.action.K g (e.symm (f x))
      rw [hf' g x]
      apply e.injective
      rw [e.apply_symm_apply, hcompact, e.apply_symm_apply]
    refine ⟨⟨e.symm.toLinearMap.comp f, hg0⟩, ?_⟩
    ext x
    change e (e.symm (f x)) = f x
    exact e.apply_symm_apply (f x)
  exact Submodule.finiteDimensional_of_le hle

end BMSZ.AC.PacketDescent
