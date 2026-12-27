import CombUnipotent.Moment.RowTypes

/-! # Matching homogeneous heads and extending along all Jordan strings -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

open Jordan

variable {T U : Module.End ℂ V} [FiniteDimensional ℂ V]

/-- Extend an equality of row pairs to a graded linear conjugacy. -/
theorem graded_match (ht : T ∈ C.p) (hu : U ∈ C.p)
    (hp : ∀ n, pair C T n = pair C U n) (nt : IsNilpotent T) (nu : IsNilpotent U) :
    ∃ f : V ≃ₗ[ℂ] V, (∀ x, U (f x) = f (T x)) ∧ ∀ x, C.S (f x) = f (C.S x) := by
  choose P h using heads C ht
  choose Q k using heads C hu
  have he (n : ℕ) := (h n).dimensions.trans ((hp n).trans (k n).dimensions.symm)
  choose g hg using fun n ↦ (h n).space.linear (k n).space
    (congrArg Prod.fst (he n)) (congrArg Prod.snd (he n))
  let A : Match T U := ⟨P,Q,fun i ↦ (h i).basis,fun i ↦ (k i).basis,g⟩
  obtain ⟨a,ha⟩ := nt
  obtain ⟨b,hb⟩ := nu
  obtain ⟨f,hf,hf'⟩ := A.extend (m := a+b) (pow_eq_zero_of_le (by omega) ha)
    (pow_eq_zero_of_le (by omega) hb)
  refine ⟨f,hf,?_⟩
  let R := ker (C.S ∘ₗ f.toLinearMap - f.toLinearMap ∘ₗ C.S)
  have hr (x) : x ∈ R ↔ C.S (f x) = f (C.S x) := by
    simp only [R,mem_ker,LinearMap.sub_apply,comp_apply,LinearEquiv.coe_toLinearMap,sub_eq_zero]
  have hi (x) (hx : x ∈ R) : T x ∈ R := by
    rw [hr,← hf,hu.2,ht.2,map_neg,← hf,(hr x).mp hx]
  have hl (i : ℕ) : P i ≤ R := by
    intro x hx
    let u : P i := ⟨x,hx⟩
    have hw : ((k i).involution (g i u)).val = f ((h i).involution u).val := by
      rw [hf']
      exact congrArg Subtype.val (hg i u)
    rw [Homogeneous.involution_apply,Homogeneous.involution_apply,map_smul] at hw
    rw [hr]
    change C.S (f u.val) = f (C.S u.val)
    rw [hf']
    exact smul_right_injective V (by simp : (-1 : ℂ)^i ≠ 0) hw
  have htop := spans (H := P) (fun i ↦ (h i).basis) ha hi (fun i _ ↦ hl i)
  exact fun x ↦ (hr x).mp (by rw [htop]; trivial)

end Signed

end BMSZ.Moment
