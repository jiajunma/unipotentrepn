import CombUnipotent.Orbit.ExactDeterminant

/-! # Determinant of a product of maps on spaces of unequal dimensions -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap

variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module ℂ (M i)] [∀ i, FiniteDimensional ℂ (M i)]

theorem det_one_factor (i : ι) (f : M i ≃ₗ[ℂ] M i) (F : Module.End ℂ (∀ i, M i))
    (hi : ∀ x, F x i = f (x i)) (hj : ∀ x j, j ≠ i → F x j = x j) :
    LinearMap.det F = LinearMap.det f.toLinearMap := by
  classical
  let π : (∀ i, M i) →ₗ[ℂ] M i := LinearMap.proj i
  have hs : Function.Surjective π := fun x ↦ ⟨Pi.single i x,Pi.single_eq_same _ _⟩
  have hk (x : ker π) : F x = (LinearMap.id (R := ℂ) (M := ker π) x).val := by
    ext j
    by_cases he : j = i
    · subst j
      have hx : x.val i = 0 := mem_ker.mp x.prop
      rw [hi,hx,map_zero]
      exact hx.symm
    exact hj _ _ he
  have he (x) : f.symm.toLinearMap (π (F x)) = π x := by
    change f.symm (F x i) = x i
    rw [hi,f.symm_apply_apply]
  have hd := det_exact π hs rfl F LinearMap.id f.symm.toLinearMap hk he
  have hh : f.symm.toLinearMap ∘ₗ f.toLinearMap = LinearMap.id := by ext; simp
  have hr := congrArg (· * LinearMap.det f.toLinearMap) hd
  rwa [mul_assoc,← LinearMap.det_comp,hh,det_id,det_id,one_mul,mul_one] at hr

theorem det_family (f : ∀ i, M i ≃ₗ[ℂ] M i) :
    LinearMap.det (LinearEquiv.piCongrRight f).toLinearMap =
      ∏ i, LinearMap.det (f i).toLinearMap := by
  classical
  let A (s : Finset ι) := (LinearEquiv.piCongrRight fun i ↦
    if i ∈ s then f i else LinearEquiv.refl ℂ (M i)).toLinearMap
  have ha (s : Finset ι) (x) (i) : A s x i = if i ∈ s then f i (x i) else x i := by
    simp only [A,LinearEquiv.coe_toLinearMap,LinearEquiv.piCongrRight_apply]
    split <;> rfl
  have he (s : Finset ι) : LinearMap.det (A s) = ∏ i ∈ s, LinearMap.det (f i).toLinearMap := by
    induction s using Finset.induction_on with
    | empty =>
      have e : A ∅ = LinearMap.id := by ext; simp [ha]
      rw [e,det_id,Finset.prod_empty]
    | @insert i s hi ih =>
      have e : A (insert i s) = A {i} ∘ₗ A s := by
        apply LinearMap.ext; intro x; funext j
        by_cases hj : j = i
        · subst j; simp [ha,hi]
        simp [ha,hj]
      rw [e,LinearMap.det_comp,ih,Finset.prod_insert hi,
        det_one_factor i (f i) (A {i}) (by simp [ha]) (by intro x j hj; simp [ha,hj])]
  simpa [A] using he Finset.univ

end BMSZ.Orbit
