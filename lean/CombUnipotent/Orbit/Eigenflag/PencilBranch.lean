import CombUnipotent.Orbit.Eigenflag.LineBranch
import CombUnipotent.Orbit.Eigenflag.PencilIncidence

/-! # Components of the actual pencils and their Cartan transforms -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

open MvPolynomial

variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}

/-- In centred coordinates the pencil has velocity (H,1). -/
theorem pencil_in_image {H : Module.End ℂ V} (ht : T ∈ C.g)
    (hP : admissible C T xs k P) (hh : parameter_direction C P H) (a : ℂ) :
    a • ((⟨H,hh.1⟩,1) : C.g × ℂ) ∈ incidence_image C T xs k := by
  refine ⟨P,?_⟩
  change incidence C xs k (T + a • H) (a • (1 : ℂ)) P
  rw [smul_eq_mul,mul_one]
  exact incidence_pencil ht hP hh a

/-- Each actual pencil selects exactly one minimal prime.
The transformed pencil factors through its contracted prime. -/
theorem pencil_branch (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    {H : Module.End ℂ V} (hP : admissible C T xs k P) (hh : parameter_direction C P H) :
    ∃ p : minimalPrimes (image_completion T xs k b),
      line_on_branch T xs k b (⟨H,hh.1⟩,1) p.val ∧
      (∀ q : minimalPrimes (image_completion T xs k b),
        line_on_branch T xs k b (⟨H,hh.1⟩,1) q.val → q = p) ∧
      ∀ e, cartan_action T xs k b e →
        line_on_branch T xs k b (cartan_matrix C ⟨H,hh.1⟩,1)
          (p.val.comap e.toRingEquiv.toRingHom) := by
  obtain ⟨p,hp',hu⟩ := line_branch_unique b hp hk h₂ he ht hc
    (pencil_in_image ht hP hh) rfl
  exact ⟨p,hp',hu,fun _ h ↦ hp'.cartan h⟩

end BMSZ.Orbit.Eigenflag
