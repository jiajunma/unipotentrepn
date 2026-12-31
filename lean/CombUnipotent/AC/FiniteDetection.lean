import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-! # Finite families for separation and a free ambient module -/

namespace BMSZ.AC.Saturation
open Module

theorem detect {B : Type} [Ring B] {ι : Type} (x : ι → B) (y : B) (hy : y ≠ 0)
    (hp : ∀ a b : B, (∀ r, a*r*b = 0) → a = 0 ∨ b = 0)
    (h : ∀ r : B, r*y ∈ Submodule.span Bᵐᵒᵖ (Set.range x)) :
  Function.Injective (fun a : B ↦ fun i ↦ a*x i) :=
  by
    intro a b hab
    have hspan : ∀ z, z ∈ Submodule.span Bᵐᵒᵖ (Set.range x) → (a - b) * z = 0 := by
      intro z hz
      refine Submodule.span_induction (motive := fun z _ ↦ (a - b) * z = 0) ?_ ?_ ?_ ?_ hz
      · intro w hw
        rcases hw with ⟨i, rfl⟩
        have hi : a * x i = b * x i := congrFun hab i
        rw [sub_mul, hi, sub_self]
      · exact mul_zero _
      · intro u v hu hv ihu ihv
        rw [mul_add, ihu, ihv, add_zero]
      · intro s z hz ih
        rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, ih, zero_mul]
    have hor : a - b = 0 ∨ y = 0 :=
      hp (a - b) y (fun r => by
        have hr := hspan (r * y) (h r)
        rwa [← mul_assoc] at hr)
    rcases hor with hab0 | hy0
    · exact sub_eq_zero.mp hab0
    · exact (hy hy0).elim

theorem stable_preimages {B E : Type} [Ring B] [AddCommGroup E] [Module B E] [IsNoetherian B E]
    (L : Submodule B E) (u : ℕ → E →ₗ[B] E)
    (h : ∀ (n : ℕ) (x : E), u n x ∈ L → u (n+1) x ∈ L) :
  ∃ c : ℕ, ∀ x, u (c+1) x ∈ L → u c x ∈ L :=
  by
    let f : ℕ →o Submodule B E :=
      ⟨fun n ↦ L.comap (u n),
        monotone_nat_of_le_succ (fun n ↦ by
          intro x hx
          exact h n x hx)⟩
    obtain ⟨c, hc⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
    refine ⟨c, fun x hx ↦ ?_⟩
    change x ∈ f c
    rw [hc (c + 1) (Nat.le_succ c)]
    exact hx

theorem free_injection {P M : Type} [CommRing P] [IsDomain P] [AddCommGroup M] [Module P M]
    [Module.Finite P M] [Module.IsTorsionFree P M] :
  ∃ (ι : Type) (_ : Fintype ι) (j : M →ₗ[P] (ι → P)), Function.Injective j :=
  by
    classical
    obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := P) (M := M)
    obtain ⟨s, hs, a, ha, hamem⟩ := exists_linearIndepOn_smul_mem_span hv
    let w : s → M := v ∘ (Subtype.val : s → Fin n)
    let N : Submodule P M := Submodule.span P (Set.range w)
    have hind : LinearIndependent P w := hs
    let φ : M →ₗ[P] M := LinearMap.lsmul P M a
    have hm : ∀ m, φ m ∈ N := by
      intro m
      have h := hamem m
      rw [Set.image_eq_range] at h
      exact h
    have hker : LinearMap.ker φ = ⊥ := LinearMap.ker_lsmul ha
    have hφ : Function.Injective φ := LinearMap.ker_eq_bot.mp hker
    have hc_inj : Function.Injective (φ.codRestrict N hm) :=
      fun x y h => hφ (congrArg (fun z : ↥N => (z : M)) h)
    have he_inj : Function.Injective (Basis.equivFun (Module.Basis.span hind)) :=
      (Basis.equivFun (Module.Basis.span hind)).injective
    refine ⟨↥s, inferInstance,
      (Basis.equivFun (Module.Basis.span hind)).toLinearMap.comp (φ.codRestrict N hm), ?_⟩
    intro x y hxy
    apply hc_inj
    apply he_inj
    exact hxy

end BMSZ.AC.Saturation
