import CombUnipotent.LeviExtension.PencilFibreProjection
import CombUnipotent.LeviExtension.PencilFibreLift
import CombUnipotent.LeviExtension.PencilFibreKernel

/-! # The global pencil fibre kernel is linearly equivalent to the product of local fibre kernels -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {ι : Type} [Fintype ι] {W : ι → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (D N : ∀ i, End ℂ (W i)) (n : ℕ) (a : ℂ)

/-- The global pencil fibre kernel is linearly equivalent to the product of local fibre kernels. -/
theorem pencil_fibre_split (D N : ∀ i, End ℂ (W i)) (n : ℕ) (a : ℂ) : Nonempty (↥(pencilFibreKernel (sumMap D) (sumMap N) n a) ≃ₗ[ℂ] (∀ i, ↥(pencilFibreKernel (D i) (N i) n a))) := by
  have projMem (v : ↥(pencilFibreKernel (sumMap D) (sumMap N) n a)) (i : ι) :
      v.val i ∈ pencilFibreKernel (D i) (N i) n a := by
    exact pencil_fibre_projection (D := D) (N := N) (n := n) (a := a)
      (v := v.val) (h := v.property) (i := i)
  have liftMem (u : ∀ i, ↥(pencilFibreKernel (D i) (N i) n a)) :
      (fun i => (u i).val) ∈ pencilFibreKernel (sumMap D) (sumMap N) n a := by
    exact pencil_fibre_lift (D := D) (N := N) (n := n) (a := a)
      (v := fun i => (u i).val) (h := fun i => (u i).property)
  let E : (↥(pencilFibreKernel (sumMap D) (sumMap N) n a)) ≃ₗ[ℂ]
      (∀ i, ↥(pencilFibreKernel (D i) (N i) n a)) :=
    { toFun := fun v i => ⟨v.val i, projMem v i⟩
      invFun := fun u => ⟨fun i => (u i).val, liftMem u⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        rfl
      right_inv := by
        intro u
        funext i
        apply Subtype.ext
        rfl
      map_add' := by
        intro v w
        funext i
        apply Subtype.ext
        change v.val i + w.val i = v.val i + w.val i
        rfl
      map_smul' := by
        intro r v
        funext i
        apply Subtype.ext
        change r • v.val i = r • v.val i
        rfl }
  exact ⟨E⟩

end BMSZ.Theory.LeviExtension.Effective
