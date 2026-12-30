import CombUnipotent.Orbit.Eigenflag.GraphAction
import CombUnipotent.Orbit.Eigenflag.GraphPrimeIndices
import CombUnipotent.Orbit.Eigenflag.GraphSectionAction
import CombUnipotent.Orbit.Eigenflag.GraphPowerReindex

/-! # The projection and common section in the intrinsic indexing -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  {ι σ : Type*} [Finite σ] {v : A →ₐ[K] (ι → MvPowerSeries σ K)} {w : σ → A} {s : A}
  {e : A →ₐ[K] A} {u : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K}
  {π : Equiv.Perm (minimalPrimes A)}

/-- A finite section over a Noetherian series ring makes the family
Noetherian, without an assumption about its presentation. -/
theorem graph_noetherian (hv : GraphFamily v w s) : IsNoetherianRing A := by
  obtain ⟨g,_,_,hg⟩ := hv.finite_section
  let _ := g.toRingHom.toAlgebra
  have : Module.Finite (MvPowerSeries σ K) A := hg
  exact IsNoetherianRing.of_finite (MvPowerSeries σ K) A

/-- Relabel by the actual kernels. The induced substitution on every
coordinate and contraction of primes determine the action on the entire
product and on any common section. -/
theorem graph_prime_action (hv : GraphFamily v w s)
    (hp : ∀ p, (π p).val = p.val.comap e.toRingHom)
    (hw : ∀ k i, v (e (w k)) i = u (X k)) :
    ∃ (L : minimalPrimes A ≃ ι) (f : A →+* (minimalPrimes A → MvPowerSeries σ K)),
      (∀ p, graph_kernel v.toRingHom (L p) = p.val) ∧
      (∀ a p, f a p = v a (L p)) ∧ Function.Injective f ∧ (∃ n, power_bound f s n) ∧
      (∀ a p, f (e a) p = u (f a (π p))) ∧
      ∀ g : MvPowerSeries σ K →ₐ[K] A, common_section v.toRingHom g.toRingHom →
        ∀ z, e (g z) = g (u z) := by
  obtain ⟨P,hP⟩ := graph_prime_indices hv
  let L := P.symm
  let f := RingHom.pi fun p ↦ (Pi.evalRingHom _ (L p)).comp v.toRingHom
  have hk (p) : graph_kernel v.toRingHom (L p) = p.val :=
    (hP _).symm.trans (congrArg Subtype.val (P.apply_symm_apply p))
  have hf (a p) : f a p = v a (L p) := rfl
  obtain ⟨hi,hb⟩ := graph_power_reindex hv L hf
  have he (a p) : v (e a) (L p) = u (v a (L (π p))) := by
    apply graph_action hv _ (fun k ↦ hw k (L p)) a
    rw [hk,hk,hp]
  refine ⟨L,f,hk,hf,hi,hb,he,fun g hg z ↦ ?_⟩
  apply graph_section_action hv (π := fun i ↦ L (π (P i))) _ hg z
  intro a i
  have h := he a (P i)
  rw [show L (P i) = i from P.symm_apply_apply i] at h
  exact h

end BMSZ.Orbit.Eigenflag
