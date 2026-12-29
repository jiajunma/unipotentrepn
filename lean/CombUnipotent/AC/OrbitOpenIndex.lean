import CombUnipotent.AC.OrbitKernels
import CombUnipotent.AC.OrbitKernelImage
import CombUnipotent.AC.OrbitQuotient
import CombUnipotent.AC.OrbitConnecting

/-! # Composition of indices off a closed complement
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P)
variable {G : Type*} [AddCommGroup G] {S : ModuleCat.{0} R → Prop}
    {v : ModuleCat.{0} R → G}

/-- The index is additive under composition. Additivity is used only on
the two middle exact sequences and on the two ends of the six-term sequence.
No equivariant splitting and no freeness of the modules are required. -/
theorem open_index (h : additive S v) (hf : away S f) (hg : away S g)
    (hc : away S (g.comp f)) :
    index v (g.comp f) = index v g + index v f := by
  have a := value_image h f (g.comp f).ker hc.1
  rw [inf_eq_right.mpr (upper_kernel f g).2, kernel_image] at a
  have b := value_image h f.range.mkQ g.ker hg.1
  rw [Submodule.ker_mkQ, inf_comm] at b
  have c := value_quotient h f.range g.ker hf.2
  rw [value_connecting f g h.1] at c
  have d := value_quotient h (g.comp f).range g.range hc.2
  have le : (g.comp f).range ≤ g.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩
  rw [sup_eq_right.mpr le] at d
  unfold index
  rw [a, b, c, d]
  abel

end BMSZ.AC.Orbit
