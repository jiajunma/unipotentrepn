import CombUnipotent.LeviExtension.PencilFibreSource
import CombUnipotent.LeviExtension.PencilFibreTarget
import CombUnipotent.LeviExtension.PencilFibreKernel
import CombUnipotent.LeviExtension.PencilColumnSign
import CombUnipotent.LeviExtension.PencilStringResidual
import CombUnipotent.Analysis.IntegralMarkOrbitEndpoints

/-! # Evaluation at slot zero gives the required linear equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : ClassicalSpace V) (m n : ℕ) (a : ℂ)

/-- Evaluation at slot zero gives the required linear equivalence. -/
theorem pencil_fibre_dimension (h : n ≤ m) :
    finrank ℂ (pencilFibreKernel (diag Q m) (shift m) n a) = finrank ℂ (Q.S.eigenspace a) := by
  let f : pencilFibreKernel (diag Q m) (shift m) n a →ₗ[ℂ] Q.S.eigenspace a :=
    { toFun := fun x =>
        ⟨x.1 0, by
          rw [Module.End.mem_eigenspace_iff]
          exact (pencil_fibre_target (Q := Q) (m := m) (n := n) (a := a) x.1 x.2).2⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        rfl
      map_smul' := by
        intro c x
        apply Subtype.ext
        rfl }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hval : x.1 0 = y.1 0 := congrArg Subtype.val hxy
    have hx := (pencil_fibre_target (Q := Q) (m := m) (n := n) (a := a) x.1 x.2).1
    have hy := (pencil_fibre_target (Q := Q) (m := m) (n := n) (a := a) y.1 y.2).1
    calc
      x.1 = slot 0 (x.1 0) := hx
      _ = slot 0 (y.1 0) := by rw [hval]
      _ = y.1 := hy.symm
  have hf_surj : Function.Surjective f := by
    intro y
    have hy := y.2
    rw [Module.End.mem_eigenspace_iff] at hy
    have hz := pencil_fibre_source (Q := Q) (m := m) (n := n) (a := a) h y.1 hy
    refine ⟨⟨slot 0 y.1, hz⟩, ?_⟩
    apply Subtype.ext
    change (slot (0 : Fin (m + 1)) y.1) 0 = y.1
    simp [slot]
  exact (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).finrank_eq

end BMSZ.Theory.LeviExtension.Effective
