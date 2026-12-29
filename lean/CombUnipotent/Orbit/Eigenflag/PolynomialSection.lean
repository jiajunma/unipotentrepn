import CombUnipotent.Orbit.Eigenflag.LimitDimension
import CombUnipotent.Orbit.PolynomialRank

/-! # Polynomial lifts along the finite filtration -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {s : ℂ} {n : ℕ}

open Zariski
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Coordinatewise polynomial family of linear maps on a line. -/
def polynomial_family (f : ℂ → W →ₗ[ℂ] V) : Prop :=
  ∀ w (l : Dual ℂ V), (fun s ↦ l (f s w)) ∈ functions ℂ

omit [FiniteDimensional ℂ V] in
theorem tail_section (T H : Module.End ℂ V) (n : ℕ) :
    ∃ f : tails T H (n+1) →ₗ[ℂ] tails T H n,
      ∀ u, T (f u) = (H+1) u := by
  let M := T.domRestrict (tails T H n)
  let L := (H+1).domRestrict (tails T H (n+1))
  have hl (u : tails T H (n+1)) : L u ∈ range M := by
    obtain ⟨v,hv,e⟩ := (show (H+1) u ∈ (tails T H n).map T from u.prop)
    exact ⟨⟨v,hv⟩,e⟩
  obtain ⟨g,hg⟩ := M.rangeRestrict.exists_rightInverse_of_surjective
    (range_eq_top.mpr (fun y ↦ by obtain ⟨x,hx⟩ := y.prop; exact ⟨x,Subtype.ext hx⟩))
  refine ⟨g ∘ₗ L.codRestrict _ hl,fun u ↦ ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hg ⟨L u,hl u⟩)

omit [FiniteDimensional ℂ V] in
/-- Every tail space admits a polynomial lift with constant
shifted image. The recursion requires no division by the parameter. -/
theorem polynomial_tail (T H : Module.End ℂ V) (n : ℕ) :
    ∃ f : ℂ → tails T H n →ₗ[ℂ] V, polynomial_family f ∧ f 0 = (tails T H n).subtype ∧
      ∀ (s : ℂ) u, (T + s • (H+1)) (f s u) = T u := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ (tails T H 0).subtype,fun u l ↦ constant _,rfl,fun s u ↦ ?_⟩
    have he : u.val = 0 := by
      have e := u.prop
      simpa only [tails,Submodule.mem_bot] using e
    change (T + s • (H+1)) u.val = T u.val
    rw [he,map_zero,map_zero]
  | succ n ih =>
    obtain ⟨f,hf,_,he⟩ := ih
    obtain ⟨g,hg⟩ := tail_section T H n
    refine ⟨fun s ↦ (tails T H (n+1)).subtype - s • (f s ∘ₗ g),?_,by simp,?_⟩
    · intro u l
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,comp_apply,map_sub,map_smul,smul_eq_mul]
      exact (functions ℂ).sub_mem (constant _) ((functions ℂ).mul_mem
        (linear LinearMap.id) (hf (g u) l))
    · intro s u
      change (T + s • (H+1)) (u.val - s • f s (g u)) = T u
      rw [map_sub,map_smul,he,hg,LinearMap.add_apply,LinearMap.smul_apply,add_sub_cancel_right]

end BMSZ.Orbit.Eigenflag
