import CombUnipotent.Orbit.Eigenflag.GraphScalarRadical
import CombUnipotent.Orbit.Eigenflag.ScalarZero
import CombUnipotent.Orbit.Eigenflag.SplitResidue

/-! # Common contraction and reduced fibre of a formal graph family -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPowerSeries

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  {ι σ : Type*}

  {v : A →ₐ[K] (ι → MvPowerSeries σ K)} {w : σ → A} {j : σ}
  {g : MvPowerSeries σ K →ₐ[K] A}

/-- The support ideal in the completed source comes from
the same variable ideal on every component. -/
theorem graph_contraction (hv : GraphFamily v w (w j))
    (hc : ∀ x i l, X j ∣ v x i - v x l) (i : ι) :
    (Ideal.span {w j} : Ideal A).radical =
      (Ideal.span {X j}).comap ((Pi.evalAlgHom K _ i).comp v).toRingHom := by
  obtain ⟨n,hn⟩ := hv.bounded
  exact graph_scalar_radical hv.injective hn (hv.coordinates j) (scalar_prime j) hc i

theorem graph_special_prime (hv : GraphFamily v w (w j))
    (hc : ∀ x i l, X j ∣ v x i - v x l) [Nonempty ι] :
    (Ideal.span {w j} : Ideal A).radical.IsPrime := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [graph_contraction hv hc i]
  have := scalar_prime (K := K) j
  exact Ideal.comap_isPrime _ _

/-- The same quotient isomorphism intertwines every component
projection with the common section in the reverse direction. -/
theorem graph_reduced_fibre (hv : GraphFamily v w (w j))
    (hc : ∀ x i l, X j ∣ v x i - v x l)
    (hg : common_section v.toRingHom g.toRingHom) [Nonempty ι] :
    ∃ e : (A ⧸ (Ideal.span {w j} : Ideal A).radical) ≃ₐ[K]
        (MvPowerSeries σ K ⧸ Ideal.span {X j}),
      (∀ a i, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (v a i)) ∧
      ∀ z, e.symm (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (g z) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨e,he,he'⟩ := split_residue (g := g) (graph_contraction hv hc i) (fun z ↦ hg z i)
  refine ⟨e,fun a l ↦ (he a).trans ?_,he'⟩
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hc a i l))

end BMSZ.Orbit.Eigenflag
