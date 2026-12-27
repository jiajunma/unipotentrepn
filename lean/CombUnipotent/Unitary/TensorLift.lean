import CombUnipotent.Unitary.MomentSource

/-! # Every self-adjoint operator comes from an actual tensor over its image -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

open scoped TensorProduct
namespace Moment
variable (Q R)
variable [FiniteDimensional ℂ W]

/-- The coordinates obtained by pairing against a basis are independent. -/
theorem dual_frame (Y : Adjoint R N) (b : Basis (Fin (finrank ℂ W)) ℂ W) :
    ∃ w : Fin (finrank ℂ W) → W, ∀ i j, R.B (w i) (b j) = if j = i then 1 else 0 := by
  let f : W →ₗ[ℂ] (Fin (finrank ℂ W) → ℂ) :=
    LinearMap.pi fun j ↦ ⟨⟨fun x ↦ R.B x (b j),fun _ _ ↦ R.add _ _ _⟩,fun _ _ ↦ R.smul _ _ _⟩
  have hi : ker f = ⊥ := by
    rw [ker_eq_bot']
    intro x hx
    let evalX : W →ₗ⋆[ℂ] ℂ :=
      ⟨⟨R.B x,fun _ _ ↦ R.add_right _ _ _⟩,fun _ _ ↦ R.smul_right _ _ _⟩
    have hz : evalX = 0 := b.ext fun i ↦ congrFun hx i
    exact Y.nonsingular _ (fun y ↦ DFunLike.congr_fun hz y)
  have hs : Function.Surjective f := by
    rw [← range_eq_top]
    apply Submodule.eq_of_le_of_finrank_le le_top
    have hd := f.finrank_range_add_finrank_ker
    rw [hi,finrank_bot,add_zero] at hd
    simp [hd]
  choose w hw using fun i ↦ hs (fun j ↦ if j = i then 1 else 0)
  exact ⟨w,fun i j ↦ congrFun (hw i) j⟩

theorem tensor_preimage (Y : Adjoint R N) (A : W →ₗ⋆[ℂ] V) :
    ∃ z : V ⊗[ℂ] W, left R z = A := by
  let b := Module.finBasis ℂ W
  obtain ⟨w,hw⟩ := dual_frame R Y b
  refine ⟨∑ i, A (b i) ⊗ₜ[ℂ] w i,b.ext fun j ↦ ?_⟩
  rw [map_sum,LinearMap.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [hw]
  intro i _ h
  simp [hw,Ne.symm h]

theorem tensor_pair {A : W →ₗ⋆[ℂ] V} {B : V →ₗ⋆[ℂ] W} (Y : Adjoint R N)
    (h : Moment Q R A B T N) : ∃ z : V ⊗[ℂ] W, top Q R z = T ∧ bottom Q R z = N := by
  obtain ⟨z,hz⟩ := tensor_preimage R Y A
  have hb : right Q z = B := by
    ext x
    apply sub_eq_zero.mp
    apply Y.nonsingular
    intro y
    rw [sub_eq_add_neg,R.add,← neg_one_smul ℂ,R.smul,neg_one_mul,← transpose,hz,h.adj,
      add_neg_cancel]
  refine ⟨z,?_,?_⟩
  · rw [top,hz,hb]
    exact LinearMap.ext fun x ↦ (h.large x).symm
  · rw [bottom,hz,hb]
    exact LinearMap.ext fun x ↦ (h.small x).symm

theorem realize [FiniteDimensional ℂ V] (X : Adjoint Q T) :
    ∃ (R : Hermitian (range T)) (z : V ⊗[ℂ] range T),
      top Q R z = T ∧ Adjoint R (bottom Q R z) := by
  obtain ⟨R,A,B,h,Y⟩ := factor X
  obtain ⟨z,hz,hn⟩ := tensor_pair Q R Y h
  exact ⟨R,z,hz,hn.symm ▸ Y⟩

end Moment

end BMSZ.TypeA.Induction
