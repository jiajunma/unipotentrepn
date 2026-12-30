import CombUnipotent.Orbit.Eigenflag.GraphAgreement

/-! # Transport of the graph comparison along a relabelling -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {ι σ : Type*} {v : A →ₐ[K] (ι → MvPowerSeries σ K)} {w : σ → A} {s : A}

/-- Both the inclusion and the bound hold with every equivalent indexing. -/
theorem graph_power_reindex (hv : GraphFamily v w s) {κ : Type*} (L : κ ≃ ι)
    {f : A →+* (κ → MvPowerSeries σ K)} (hf : ∀ a i, f a i = v a (L i)) :
  Function.Injective f ∧ ∃ n, power_bound f s n := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    apply hv.injective
    funext i
    have h := congrFun hab (L.symm i)
    rw [hf, hf, Equiv.apply_symm_apply] at h
    exact h
  · obtain ⟨n, hn⟩ := hv.bounded
    refine ⟨n, fun y => ?_⟩
    obtain ⟨a, ha⟩ := hn (fun i => y (L.symm i))
    refine ⟨a, funext fun j => ?_⟩
    have h := congrFun ha (L j)
    simp only [Pi.mul_apply, Pi.pow_apply, Equiv.symm_apply_apply] at h
    rw [Pi.mul_apply, Pi.pow_apply, hf, hf]
    exact h

end BMSZ.Orbit.Eigenflag
