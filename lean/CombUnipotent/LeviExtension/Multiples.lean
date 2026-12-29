import CombUnipotent.LeviExtension.Pullback

/-! # Transport of all powers of the ideal of the zero section -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.SectionTen.Moment Module
open scoped Classical

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [AddCommGroup N] [Module ℂ N] [Module B N] [IsScalarTower ℂ B N]
    {φ : A →ₐ[ℂ] B} {e : M ≃ₗ[ℂ] N}

namespace Descent
variable (h : Descent φ e)
include h

/-- The inverse image ideal acts on the module exactly through
the given ideal. This works after taking powers, even though
taking the inverse image of ideals need not commute with powers. -/
theorem transport (I : Ideal A) (J : Ideal B) (hIJ : I.map φ.toRingHom = J) :
    ((multiple M I).restrictScalars ℂ).map e.toLinearMap =
      (multiple N J).restrictScalars ℂ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change x ∈ I • (⊤ : Submodule A M) at hx
    change e x ∈ multiple N J
    refine Submodule.smul_induction_on (p := fun z ↦ e z ∈ multiple N J) hx ?_ ?_
    · intro a ha z _
      rw [h.compatible]
      have hJ : φ a ∈ J := hIJ ▸ Ideal.mem_map_of_mem φ.toRingHom ha
      exact Submodule.smul_mem_smul hJ Submodule.mem_top
    intro x y hx hy
    rw [map_add]
    exact (multiple N J).add_mem hx hy
  intro hy
  change y ∈ J • (⊤ : Submodule B N) at hy
  let U := ((multiple M I).restrictScalars ℂ).map e.toLinearMap
  refine Submodule.smul_induction_on (p := fun z ↦ z ∈ U) hy ?_
    (fun _ _ hx hy ↦ U.add_mem hx hy)
  intro b hb z _
  rw [← hIJ] at hb
  obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective φ.toRingHom h.onto).mp hb
  obtain ⟨x,rfl⟩ := e.surjective z
  exact ⟨a • x,Submodule.smul_mem_smul ha (show x ∈ (⊤ : Submodule A M) from trivial),
    h.compatible _ _⟩

theorem powers (J : Ideal B) (n : ℕ) :
    ((power M (J.comap φ.toRingHom) n).restrictScalars ℂ).map e.toLinearMap =
      (power N J n).restrictScalars ℂ := by
  apply h.transport
  rw [Ideal.map_pow,Ideal.map_comap_of_surjective _ h.onto]

def onPower (J : Ideal B) (n : ℕ) :
    power M (J.comap φ.toRingHom) n ≃ₗ[ℂ] power N J n :=
  e.ofSubmodules _ _ (h.powers J n)

theorem power_compatible (J : Ideal B) (n : ℕ) : Descent φ (h.onPower J n) := by
  refine ⟨h.onto,?_⟩
  intro a x
  exact Subtype.ext (h.compatible a x.val)

end Descent

end BMSZ.Theory.LeviExtension
