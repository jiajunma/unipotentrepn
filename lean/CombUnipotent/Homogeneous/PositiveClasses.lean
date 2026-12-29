import CombUnipotent.Homogeneous.AlgebraicComplex

/-! # The partial order on complex coefficients defined by actual bundle classes -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

open scoped TensorProduct
variable {α : Type} {P : Fibres α} {x y z : Classes P}

theorem injective_rank : Function.Injective (fun v : α →₀ ℤ ↦ (1 : ℂ) ⊗ₜ[ℤ] v) := by
  intro u v h
  ext i
  let l : (α →₀ ℤ) →ₗ[ℤ] ℂ := (Algebra.linearMap ℤ ℂ).comp (FunLike.evalLinearMap ℤ (α →₀ ℤ) i)
  have e := congrArg (LinearMap.liftBaseChange ℂ l) h
  simp only [LinearMap.liftBaseChange_tmul,one_smul,l,comp_apply,FunLike.evalLinearMap_apply] at e
  exact (Int.cast_injective (α := ℂ)) e

theorem actual_zero (P : Fibres α) : (0 : Classes P) ∈ actual P :=
  ⟨0,P.effective.zero_mem,TensorProduct.tmul_zero _ _⟩

theorem actual_add (hx : x ∈ actual P) (hy : y ∈ actual P) : x + y ∈ actual P := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a+b,P.effective.add_mem ha hb,TensorProduct.tmul_add _ _ _⟩

theorem actual_rank_zero (hx : x ∈ actual P) (hr : complexRank P x = 0) : x = 0 := by
  obtain ⟨a,ha,rfl⟩ := hx
  rw [complexRank,LinearMap.baseChange_tmul] at hr
  have h0 : P.weak a = 0 := injective_rank (hr.trans (TensorProduct.tmul_zero _ _).symm)
  rw [(P.weak_effective ha).2 h0,TensorProduct.tmul_zero]

theorem actual_pointed (hx : x ∈ actual P) (hy : y ∈ actual P) (h : x+y = 0) : x = 0 := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  rw [← TensorProduct.tmul_add] at h
  have he := congrArg (complexRank P) h
  rw [complexRank,LinearMap.baseChange_tmul,map_zero] at he
  have h0 : P.weak (a+b) = 0 := injective_rank (he.trans (TensorProduct.tmul_zero _ _).symm)
  rw [map_add] at h0
  have h' := (add_eq_zero_iff_of_nonneg (P.weak_effective ha).1 (P.weak_effective hb).1).mp h0
  rw [(P.weak_effective ha).2 h'.1,TensorProduct.tmul_zero]

/-- The partial order (4.9) on the complex vector space. -/
@[instance_reducible] def classOrder (P : Fibres α) : PartialOrder (Classes P) where
  le x y := y-x ∈ actual P
  le_refl x := by rw [sub_self]; exact actual_zero P
  le_trans x y z h k := by
    have h' := actual_add (x := z-y) (y := y-x) k h
    rwa [sub_add_sub_cancel] at h'
  le_antisymm x y h k := sub_eq_zero.mp
    (actual_pointed (x := x-y) (y := y-x) k h (by abel))

theorem classOrder_iff : (classOrder P).le x y ↔ y-x ∈ actual P := Iff.rfl

end BMSZ.Homogeneous
