import CombUnipotent.Orbit.Eigenflag.PowerVariation
import CombUnipotent.Orbit.JordanSimilarity

/-! # Linear lifts of Jordan heads along first-order matrices -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

open Jordan

variable {m n : ℕ} {H : ℕ → Submodule ℂ V}
  {f : ∀ n, H n →ₗ[ℂ] V × V} {U : Module.End ℂ (V × V)}

/-- Choose a linear lift of an entire space of Jordan heads. -/
theorem lift_head (hv : rank_velocity T A) (h : Head T n P) :
    ∃ f : P →ₗ[ℂ] V × V, (∀ u, (f u).1 = u) ∧
      ∀ u, (first_order T A ^ (n+1)) (f u) = 0 := by
  let M := T^(n+1)
  let N := power_variation T A (n+1)
  have he (u : P) : N u ∈ range M :=
    minor_equations_iff.mp (hv _) u (mem_ker.mp (h.le u.prop))
  obtain ⟨s,hs⟩ := M.rangeRestrict.exists_rightInverse_of_surjective
    (range_eq_top.mpr (fun y ↦ by obtain ⟨x,hx⟩ := y.prop; exact ⟨x,Subtype.ext hx⟩))
  let a := (N.domRestrict P).codRestrict _ he
  refine ⟨P.subtype.prod (-(s ∘ₗ a)),fun _ ↦ rfl,fun u ↦ ?_⟩
  have hs' : M.rangeRestrict (s (a u)) = a u := DFunLike.congr_fun hs _
  have hy : (T^(n+1)) (s (a u)) = N u := congrArg Subtype.val hs'
  change (first_order T A ^ (n+1)) (u.val,-s (a u)) = 0
  rw [first_order_pow,map_neg,hy,mem_ker.mp (h.le u.prop)]
  exact Prod.ext rfl (add_neg_cancel (N u))

end BMSZ.Orbit.Eigenflag
