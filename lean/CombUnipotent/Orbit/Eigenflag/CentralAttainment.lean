import CombUnipotent.Orbit.Eigenflag.SpecialImage
import CombUnipotent.Orbit.Eigenflag.BoundaryCollapse
import CombUnipotent.Orbit.LeviAttainment

/-! # Attainment of the special rank maximum at every insertion depth -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}

variable {y : C.g × ℂ}

/-- Every prescribed collapsed matrix occurs in the geometric
central fibre, even for an insertion below the first two columns. -/
theorem central_attainment [Finite τ] (ht : T ∈ C.g) (hp : Partition o xs) {A : C.g}
    (hc : HasColumns (T + A.val) (glInduce o xs [k])) :
    in_hull b (punctured_image C T xs k) (A,0) ∧
      ∀ P, incidence C xs k (T + A.val) 0 P ↔ Flag C (T + A.val) xs [k] P := by
  have hb : [k].SortedGE := by
    simp
    intro i
    exact Fin.elim0 i
  have ha := C.g.add_mem ht A.prop
  obtain ⟨P,hP⟩ := cm_flag hp hb ha hc
  exact ⟨(central_fibre ht A).mpr ⟨P,of_flag hP⟩,fun Q ↦
    (incidence_zero ha).trans (single_pair_exact hp ha hc)⟩

theorem central_maximum_exists [Finite τ] (ht : T ∈ C.g) (hp : Partition o xs)
    (he : C.ε = if o then 1 else -1) (hd : finrank ℂ V = xs.sum + 2*k) :
    ∃ A : C.g, in_hull b (punctured_image C T xs k) (A,0) ∧
      HasColumns (T + A.val) (glInduce o xs [k]) := by
  obtain ⟨X,hx,hc⟩ := (glInduce_spec hp [k]).valid.matrix he
    (by rw [glInduce_size hp,List.sum_singleton,hd])
  let A : C.g := ⟨X-T,C.g.sub_mem hx ht⟩
  have ha : HasColumns (T + A.val) (glInduce o xs [k]) := by
    change HasColumns (T + (X-T)) _
    rw [add_sub_cancel]
    exact hc
  exact ⟨A,(central_attainment ht hp ha).1,ha⟩

end BMSZ.Orbit.Eigenflag
