import CombUnipotent.AC.ReesPowerKernel
import CombUnipotent.AC.ReesOntoIntersection
import CombUnipotent.AC.ReesOntoPreimage
import CombUnipotent.AC.ReesComparison

/-! # Opposite subquotients of the same torsion filtration
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M) (I : Submodule R M)

theorem piece (hs : Function.Injective f) (h : ∀ x ∈ I, f x ∈ I) (n : ℕ) :
    Nonempty (layer (up f I n) (up f I (n+1)) ≃ₗ[R]
      layer (down f I (n+1)) (down f I n)) := by
  let D := I.comap (f^(n+1))
  let p : D →ₗ[R] up f I (n+1) :=
    D.subtype.codRestrict _ (fun x ↦ Submodule.mem_sup_right x.prop)
  let q : D →ₗ[R] down f I n :=
    ((f^(n+1)).comp D.subtype).codRestrict _ (fun x ↦
      Submodule.mem_sup_right ⟨x.prop, x.val, rfl⟩)
  apply same_layer p q
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := onto_preimage f I n x hx
    exact ⟨⟨y, hy⟩, hxy⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := onto_intersection f I n x hx
    exact ⟨⟨y, hy⟩, hxy⟩
  intro y
  exact kernel_test f I hs h n (x := y.val) y.prop

end BMSZ.AC.Rees
