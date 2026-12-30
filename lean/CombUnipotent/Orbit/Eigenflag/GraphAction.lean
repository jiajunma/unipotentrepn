import CombUnipotent.Orbit.Eigenflag.GraphAgreement

/-! # The action on a formal graph from the contraction of its kernel -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  {ι σ : Type*} [Finite σ] {v : A →ₐ[K] (ι → MvPowerSeries σ K)}
  {w : σ → A} {s : A} {e : A →ₐ[K] A}
  {u : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K}

/-- Compute the pullback of every series by testing coordinates on the
branch selected by contraction. The coordinate test is on the original
variables of the graph, with no restriction on the choice of substitution. -/
theorem graph_action (hv : GraphFamily v w s) {i j : ι}
    (hij : graph_kernel v.toRingHom j =
      (graph_kernel v.toRingHom i).comap e.toRingHom)
    (hw : ∀ k, v (e (w k)) i = u (X k)) (a : A) :
    v (e a) i = u (v a j) := by
  let r : minimalPrimes A := ⟨graph_kernel v.toRingHom j,hv.primes.ge ⟨j,rfl⟩⟩
  let g := ((Pi.evalAlgHom K _ i).comp v).comp e
  let l := u.comp ((Pi.evalAlgHom K _ j).comp v)
  have : IsAdicComplete (RingHom.ker (origin σ K).toRingHom) (MvPowerSeries σ K) :=
    origin_complete
  have heq : g = l := by
    apply hv.agree (origin σ K) (r := r)
    · exact hij.le
    · intro x hx
      change v x j = 0 at hx
      change u (v x j) = 0
      rw [hx,map_zero]
    · intro k
      change v (e (w k)) i = u (v (w k) j)
      rw [hw,hv.coordinates]
  exact DFunLike.congr_fun heq a

end BMSZ.Orbit.Eigenflag
