import CombUnipotent.Annihilator.TriangularSpan

/-! # The Borel centralizer of an element in the chosen Cartan -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag
open Module LieModule Wall
open scoped Classical

variable {D : LieData} (B : Flag D)

/-- The copy of the Cartan inside the Borel. -/
def intoBorel : B.h →ₗ[ℂ] B.b :=
  (LieSubalgebra.inclusion B.le).toLinearMap

theorem cartan_commutes (X Y : B.h) : ⁅X.val,Y.val⁆ = 0 := by
  have he : ⁅X,Y⁆ = 0 := (B.fixes ⁅X,Y⁆).symm.trans
    (B.bracket (B.intoBorel X) (B.intoBorel Y))
  exact congrArg Subtype.val he

/-- The simultaneous zero space of one adjoint operator inside the Borel. -/
def fixedBorel (H : B.h) : LieSubalgebra ℂ D.L where
  carrier := {x | x ∈ B.b ∧ ⁅H.val,x⁆ = 0}
  zero_mem' := ⟨B.b.zero_mem,lie_zero _⟩
  add_mem' {x y} hx hy :=
    ⟨B.b.add_mem hx.1 hy.1,by rw [lie_add,hx.2,hy.2,add_zero]⟩
  smul_mem' a x hx := ⟨B.b.smul_mem a hx.1,by rw [lie_smul,hx.2,smul_zero]⟩
  lie_mem' {x y} hx hy :=
    ⟨B.b.lie_mem' hx.1 hy.1,by rw [leibniz_lie,hx.2,hy.2,zero_lie,lie_zero,add_zero]⟩

theorem fixed_le (H : B.h) : B.fixedBorel H ≤ B.b := fun _ h ↦ h.1

theorem fixed_solvable (H : B.h) : LieAlgebra.IsSolvable (B.fixedBorel H) := by
  have := B.solvable
  exact (LieSubalgebra.inclusion_injective (B.fixed_le H)).lieAlgebra_isSolvable

theorem fixed_cartan (H : B.h) : B.h ≤ B.fixedBorel H :=
  fun x hx ↦ ⟨B.le hx,B.cartan_commutes H ⟨x,hx⟩⟩

/-- The non-Cartan part, with the adjoint action of the centralizer. -/
def fixedKernel (H : B.h) : LieSubmodule ℂ (B.fixedBorel H) D.L where
  carrier := {x | ∃ hx : x ∈ B.fixedBorel H, B.pr ⟨x,(B.fixed_le H) hx⟩ = 0}
  zero_mem' := ⟨(B.fixedBorel H).zero_mem,map_zero B.pr⟩
  add_mem' := by
    rintro x y ⟨hx,he⟩ ⟨hy,hf⟩
    refine ⟨(B.fixedBorel H).add_mem hx hy,?_⟩
    change B.pr (⟨x,B.fixed_le H hx⟩ + ⟨y,B.fixed_le H hy⟩) = 0
    rw [map_add,he,hf,add_zero]
  smul_mem' := by
    rintro a x ⟨hx,he⟩
    refine ⟨(B.fixedBorel H).smul_mem a hx,?_⟩
    change B.pr (a • (⟨x,B.fixed_le H hx⟩ : B.b)) = 0
    rw [map_smul,he,smul_zero]
  lie_mem := by
    rintro y x ⟨hx,_⟩
    exact ⟨(B.fixedBorel H).lie_mem' y.prop hx,
      B.bracket ⟨y.val,B.fixed_le H y.prop⟩ ⟨x,B.fixed_le H hx⟩⟩

end BMSZ.Counting.Continuation.AV.Flag
