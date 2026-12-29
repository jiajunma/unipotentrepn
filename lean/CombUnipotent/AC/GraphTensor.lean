import CombUnipotent.AC.GraphSupport

/-! # Tensor injections on the flat locus over the source support -/

noncomputable section

namespace BMSZ.AC.Graph
open TensorProduct
open scoped TensorProduct Classical

variable {k R A M N : Type} [Field k] [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem tensor_ann (r : R) (hr : r ∈ Module.annihilator R M)
    (x : A ⊗[R] M) : algebraMap R A r • x = 0 := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [smul_add,ha,hb,zero_add]
  | tmul a m =>
    rw [smul_tmul',algebraMap_smul A r a,smul_tmul,Module.mem_annihilator.mp hr,tmul_zero]

theorem tensor_change (B : Type) [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    (f : M →ₗ[R] N) (x : B ⊗[A] (A ⊗[R] M)) :
    f.lTensor B (AlgebraTensorModule.cancelBaseChange R A B B M x) =
      AlgebraTensorModule.cancelBaseChange R A B B N
        ((AlgebraTensorModule.lTensor A A f).lTensor B x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul b y =>
    induction y using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [tmul_add,map_add,map_add,map_add,map_add,ha,hb]
    | tmul => rfl

variable [Algebra k A] [Algebra.FiniteType k A] [IsAlgClosed k] {q : A}

/-- Tensoring an injection can create a kernel. It is supported off the
chosen open if the base change is flat along the indicated source support. -/
theorem tensor_torsion (H : Along k R M q)
    (f : M →ₗ[R] N) (hf : Function.Injective f)
    (x : A ⊗[R] M) (hx : f.lTensor A x = 0) : ∃ n : ℕ, q ^ n • x = 0 := by
  apply Along.torsion k R M H x (fun r hr ↦ tensor_ann r hr x)
  intro g hg
  let B := Localization.Away g
  apply (AlgebraTensorModule.cancelBaseChange R A B B M).injective
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := B) f hf
  rw [tensor_change,LinearMap.lTensor_tmul]
  change AlgebraTensorModule.cancelBaseChange R A B B N (1 ⊗ₜ[A] f.lTensor A x) = _
  rw [hx,tmul_zero,map_zero,map_zero,map_zero]

theorem tensor_away (H : Along k R M q) (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Injective (f.lTensor (Localization.Away q)) := by
  let B := Localization.Away q
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨x,rfl⟩ := (AlgebraTensorModule.cancelBaseChange R A B B M).surjective y
  rw [tensor_change,map_eq_zero_iff _ (LinearEquiv.injective _)] at hy
  have hh := away_imp q (AlgebraTensorModule.lTensor A A f) LinearMap.id
    (fun z hz ↦ tensor_torsion H f hf z hz) x hy
  rw [LinearMap.lTensor_id,LinearMap.id_apply] at hh
  rw [hh,map_zero]

end BMSZ.AC.Graph
