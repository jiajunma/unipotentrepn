import CombUnipotent.Orbit.Eigenflag.EmptyCompletion
import CombUnipotent.Orbit.Eigenflag.LocalSpecialLength

/-! # The unique graph and the length of the scalar line -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

open MvPolynomial

variable {τ : Type} {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {s : MvPolynomial τ ℂ}

open AdicCompletion
variable [Finite τ]

/-- The single formal graph is labelled by the actual empty
plane. Even before inverting the scalar the projection is onto. -/
theorem empty_branch
    (hp : Partition o xs) (h₂ : second xs ≤ 0) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [0])) (hs : ∀ a, aeval (b a) s = a.2) :
    ∃ v : image_completion T xs 0 b →ₐ[ℂ] (central_planes C T xs 0 → MvPowerSeries Unit ℂ),
      GraphFamily v (fun _ ↦ image_class T xs 0 b s) (image_class T xs 0 b s) := by
  obtain ⟨⟨P⟩,hu⟩ := empty_planes hp h₂ ht hc
  obtain ⟨e,he,_⟩ := empty_completion hp h₂ ht hc hs
  let v : image_completion T xs 0 b →ₐ[ℂ] (central_planes C T xs 0 → MvPowerSeries Unit ℂ) :=
    { toFun := fun a _ ↦ e a
      map_zero' := funext fun _ ↦ _root_.map_zero e
      map_one' := funext fun _ ↦ map_one e
      map_add' := fun a b ↦ funext fun _ ↦ map_add e a b
      map_mul' := fun a b ↦ funext fun _ ↦ map_mul e a b
      commutes' := fun c ↦ funext fun _ ↦ e.commutes c }
  let w (_ : Unit) := Ideal.Quotient.mk (image_equations T xs 0 b) s
  have hw (i) : w i ∈ image_origin T xs 0 b := by
    apply Ideal.mem_map_of_mem
    apply (variables_test _).mpr
    have h := hs 0
    rw [_root_.map_zero] at h
    exact h
  refine ⟨v,graph_family (w := w) (v := v)
    (fun _ _ h ↦ e.injective (congrFun h P)) () ⟨0,?_⟩ hw ?_⟩
  · intro y
    refine ⟨e.symm (y P),?_⟩
    rw [pow_zero,one_mul]
    funext Q
    exact (e.apply_symm_apply _).trans (congrArg y (hu.elim P Q))
  · rintro ⟨⟩ _
    exact he

theorem empty_special_length
    (hp : Partition o xs) (h₂ : second xs ≤ 0) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [0])) (hs : ∀ a, aeval (b a) s = a.2) :
    (minimalPrimes (image_completion T xs 0 b)).ncard = 1 ∧
      special_length (image_class T xs 0 b s) 1 := by
  obtain ⟨hn,hu⟩ := empty_planes hp h₂ ht hc
  obtain ⟨v,hv⟩ := empty_branch hp h₂ ht hc hs
  have ha (a : image_completion T xs 0 b) (P Q : central_planes C T xs 0) :
      MvPowerSeries.X () ∣ v a P - v a Q := by rw [hu.elim P Q,sub_self]; exact dvd_zero _
  obtain ⟨g,_,hg,_⟩ := hv.finite_section
  obtain ⟨e,he,_⟩ := graph_reduced_fibre (j := ()) hv ha hg
  have h := series_special_length (j := ()) hv rfl (graph_special_prime (j := ()) hv ha) e he
  have h1 : Nat.card (central_planes C T xs 0) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hu,hn⟩
  rw [h1,Nat.cast_one] at h
  rw [hv.primes,Set.ncard_range_of_injective hv.distinct]
  exact ⟨h1,h⟩

end BMSZ.Orbit.Eigenflag
