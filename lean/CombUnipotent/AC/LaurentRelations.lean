import CombUnipotent.AC.LaurentAtoms

/-! # Saturation of the degree zero and degree one relations -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Compact Graph
open scoped Classical

variable {I G k U V : Type} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
open Filtered
variable {F : Levels k U} {J : Levels k V}

section
variable {c : G → End k U} {D : I → End k U}

theorem relations_le {W : Submodule k U}
    (ha : ∀ g u, c g u - u ∈ W) (hx : ∀ i u, D i u ∈ W) :
    relations c D ≤ W := by
  refine sup_le ?_ (inside_le c fun g u _ ↦ ha g u)
  rintro _ ⟨z,rfl⟩
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact W.zero_mem
  | add _ _ a b => rw [map_add]; exact W.add_mem a b
  | single i u => rw [first_single]; exact hx i u

theorem compact_mem (D : I → End k U) (g : G) (u : U) : c g u - u ∈ relations c D :=
  (le_sup_right : delta c ≤ relations c D) (difference c g u)

theorem operator_mem (c : G → End k U) (i : I) (u : U) : D i u ∈ relations c D :=
  (le_sup_left : (first D).range ≤ relations c D) ⟨_,first_single D i u⟩

end

variable (a : G → Operator F 0) (X : I → Operator F 1)

abbrev upstairs := relations (fun g ↦ (a g).lift) (fun i ↦ (X i).lift)

abbrev underlying := relations (fun g ↦ (a g).op) (fun i ↦ (X i).op)

theorem upstairs_shift (u : F.rees) (hu : u ∈ upstairs a X) :
    F.shift u ∈ upstairs a X := by
  have h : upstairs a X ≤ (upstairs a X).comap F.shift := by
    apply relations_le
    · intro g v
      rw [Submodule.mem_comap,map_sub,← Operator.lift_shift]
      exact compact_mem _ _ _
    intro i v
    rw [Submodule.mem_comap,← Operator.lift_shift]
    exact operator_mem _ _ _
  exact h hu

theorem eval_upstairs (n : ℤ) (u : F.rees) (hu : u ∈ upstairs a X) :
    u.val n ∈ underlying a X := by
  let f : F.rees →ₗ[k] U := (LinearMap.proj n).comp F.rees.subtype
  have h : upstairs a X ≤ (underlying a X).comap f := by
    apply relations_le
    · intro g v
      change (a g).op (v.val (n-0)) - v.val n ∈ underlying a X
      rw [sub_zero]
      exact compact_mem _ _ _
    intro i v
    exact operator_mem (fun g ↦ (a g).op) (D := fun j ↦ (X j).op) i (v.val (n-1))
  exact h hu

theorem all_coefficients : underlying a X ≤ coefficients (upstairs a X) (upstairs_shift a X) := by
  apply relations_le
  · intro g u
    obtain ⟨j,hj⟩ := F.exhaust u
    have hj' : (a g).op u ∈ F.piece j := by simpa using (a g).raises j _ hj
    refine ⟨j,(F.piece j).sub_mem hj' hj,?_⟩
    let v := atom F j ⟨u,hj⟩
    have hv : atom F j ⟨(a g).op u,hj'⟩ = (a g).lift v := by
      apply Subtype.ext
      funext n
      change _ = (a g).op (v.val (n-0))
      by_cases hn : n = j <;> simp [v,atom_apply,hn]
    change atom F j ((⟨_,hj'⟩ : F.piece j) - ⟨u,hj⟩) ∈ upstairs a X
    rw [map_sub,hv]
    exact compact_mem _ _ _
  intro i u
  obtain ⟨j,hj⟩ := F.exhaust u
  refine ⟨j+1,(X i).raises j u hj,?_⟩
  rw [← atom_lift (X i) j ⟨u,hj⟩]
  exact operator_mem _ _ _

/-- Saturation permits a different initial witness for each coefficient.
Only the input section needs finite support. -/
theorem laurent_saturation (u : F.rees) :
    u ∈ Rees.saturation F.shift (upstairs a X) ↔ ∀ i, u.val i ∈ underlying a X := by
  constructor
  · intro hu i
    obtain ⟨n,hn⟩ := (Rees.saturation_mem _ _ (upstairs_shift a X) u).mp hu
    have h := eval_upstairs a X (i+n) _ hn
    rwa [F.shift_pow,add_sub_cancel_right] at h
  intro hu
  exact add_to_saturation _ (upstairs_shift a X) u fun i ↦ all_coefficients a X (hu i)

end BMSZ.AC.Relative
