import CombUnipotent.Orbit.Eigenflag.GraphReducedFibre
import CombUnipotent.Orbit.Eigenflag.BranchesSpecialize

/-! # The actual completed image at the prime over the scalar -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart} {o : Bool} {k : ℕ}
  {τ δ : Type} [Finite τ]
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {S : Set (C.g × ℂ)}
  {a c : τ → TrivSqZeroExt ℂ ℂ}
  {q : C.g →ₗ[ℂ] orbit_directions C T}
  {u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ)} {W : Option δ → MvPolynomial τ ℂ}

variable [Finite δ]

/-- The unique reduced special fibre, with its maps to all
branches and the inverse supplied by a finite common section. The
parameter on the left is the original polynomial scalar. -/
theorem local_reduced_fibre (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ))
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    {s : MvPolynomial τ ℂ} (hs : ∀ a, aeval (b a) s = a.2) :
    let z := image_class T xs k b s
    let p := (Ideal.span {z} : Ideal (image_completion T xs k b)).radical
    p.IsPrime ∧
      ∃ (v : image_completion T xs k b →ₐ[ℂ] (central_planes C T xs k → MvPowerSeries (Option δ) ℂ))
        (g : MvPowerSeries (Option δ) ℂ →ₐ[ℂ] image_completion T xs k b)
        (e : (image_completion T xs k b ⧸ p) ≃ₐ[ℂ]
          (MvPowerSeries (Option δ) ℂ ⧸ Ideal.span {MvPowerSeries.X none})),
        GraphFamily v (fun i ↦ g (MvPowerSeries.X i)) z ∧
        common_section v.toRingHom g.toRingHom ∧ g.toRingHom.Finite ∧
        g (MvPowerSeries.X none) = z ∧
        (∀ a i, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (v a i)) ∧
        ∀ y, e.symm (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (g y) := by
  obtain ⟨q,W,v,hq,hw,rfl,hv⟩ := local_branches b u hp hk h₂ he ht hc hs
  have := (central_planes_nonempty_finite hp hk h₂ he ht hc).1
  have ha := branches_agree_mod_scalar hp he ht (top_columns hp hk h₂ hc) hq hw hv
  obtain ⟨g,hg,hr,hf⟩ := hv.finite_section
  obtain ⟨e,he₁,he₂⟩ := graph_reduced_fibre (j := none) hv ha hr
  refine ⟨graph_special_prime (j := none) hv ha,v,g,e,?_,hr,hf,hg none,he₁,he₂⟩
  rw [show (fun i ↦ g (MvPowerSeries.X i)) = _ from funext hg]
  exact hv

end BMSZ.Orbit.Eigenflag
