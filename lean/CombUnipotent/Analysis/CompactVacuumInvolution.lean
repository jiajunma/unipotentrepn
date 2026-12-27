import CombUnipotent.Analysis.CompactVacuumInactive

/-! # An involution with determinant minus one on the positive grade -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}


namespace Fock
open Module
open scoped InnerProductSpace

theorem negative_involution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (h : 0 < finrank ℂ E) :
    ∃ v : End ℂ E, (∀ x y, ⟪v x,v y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
      (∀ x, v (v x) = x) ∧ LinearMap.det v = -1 := by
  let I := Fin (finrank ℂ E)
  let i : I := ⟨0,h⟩
  let F : I → End ℂ ℂ := fun j ↦ if j = i then -1 else 1
  let B : End ℂ (I → ℂ) := LinearMap.pi fun j ↦ (F j).comp (LinearMap.proj j)
  let b := stdOrthonormalBasis ℂ E
  let e : E ≃ₗ[ℂ] (I → ℂ) := b.repr.toLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ↦ ℂ)).toLinearEquiv
  let v := e.symm.conj B
  have he (x) : e (v x) = B (e x) := e.apply_symm_apply _
  have h₁ (x) (j : I) : b.repr (v x) j = F j (b.repr x j) := congrFun (he x) j
  refine ⟨v,?_,?_,?_⟩
  · intro x y
    rw [← b.repr.inner_map_map,← b.repr.inner_map_map x y,PiLp.inner_apply,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [h₁,h₁]
    by_cases h : j = i <;> simp [F,h]
  · intro x
    apply e.injective
    rw [he,he]
    funext j
    change F j (F j (e x j)) = e x j
    by_cases h : j = i <;> simp [F,h]
  rw [det_of_equiv e he,LinearMap.det_pi F,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [F]
  intro j _ h
  simp [F,h]

theorem grade_involution (C : ClassicalSpace V) [FiniteDimensional ℂ V] (h : 0 < C.gradingSignature.1) :
    ∃ v : End ℂ (P C), (∀ x y, C.h (v x) (v y) = C.h x y) ∧
      (∀ x, v (v x) = x) ∧ LinearMap.det v = -1 := by
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ V _ _ _ C.innerCore
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.innerCore.toCore
  obtain ⟨v,hv,hs,hd⟩ := negative_involution (E := P C) h
  exact ⟨v,fun x y ↦ hv y x,hs,hd⟩

theorem deck_involution (C : ClassicalSpace V) [FiniteDimensional ℂ V]
    (hd : C.d = -1) (h : 0 < C.gradingSignature.1) :
    ∃ k : C.realGroup, k.val ∈ C.compactGroup ∧ k*k = 1 ∧ LinearMap.det (positive C k) = -1 := by
  obtain ⟨v,hv,hs,he⟩ := grade_involution C h
  have hsq (x) : OrthogonalSum.extend C v (OrthogonalSum.extend C v x) = x := extend_square C v hd 1
    (fun y ↦ congrArg Subtype.val (hs y)) x
  have hi : Function.Injective (OrthogonalSum.extend C v) :=
    fun x y h ↦ by rw [← hsq x,← hsq y,h]
  let u := LinearEquiv.ofInjectiveEndo (OrthogonalSum.extend C v) hi
  have hu : u ∈ C.realGroup := ⟨extend_B C v hd hv,extend_J C v hd⟩
  let k : C.realGroup := ⟨u,hu⟩
  have hk : u ∈ C.complexK := C.mem_complexK.mpr ⟨hu.1,extend_S C v hd⟩
  have hm : k.val ∈ C.compactGroup := ⟨hu,hk.2⟩
  refine ⟨k,hm,Subtype.ext (LinearEquiv.ext hsq),?_⟩
  have he' : grade C k hm = v := LinearMap.ext fun x ↦ Subtype.ext (extend_pos C v hd x)
  rw [det_grade C k hm,he',he]

end Fock
end BMSZ.Analysis.Symplectic.Two
