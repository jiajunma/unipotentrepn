import CombUnipotent.Orbit.Eigenflag.SeriesInCompletion
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! # Minimal primes and finite common coordinates for formal graphs -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

variable {τ : Type*}

variable {P : Set (MvPolynomial σ K)}
  {W : τ → MvPolynomial σ K} {z : σ → MvPowerSeries τ K}

open AdicCompletion

variable {I : Ideal A}

variable {ι : Type*} [Finite σ]
  {u : AdicCompletion I A →ₐ[K] (ι → MvPowerSeries σ K)} {w : σ → A}

/-- The same ordinary coordinate classes induce a section
of every branch homomorphism simultaneously. -/
theorem graph_section (hw : ∀ j, w j ∈ I)
    (hx : ∀ j i, u (of I A (w j)) i = X j) :
    ∃ g : MvPowerSeries σ K →ₐ[K] AdicCompletion I A,
      (∀ j, g (X j) = of I A (w j)) ∧ common_section u.toRingHom g.toRingHom := by
  obtain ⟨g,hg⟩ := series_in_completion K hw
  refine ⟨g,hg,fun z i ↦ ?_⟩
  let v := ((Pi.evalAlgHom K _ i).comp u).comp g
  apply fixed_series (u := v) _ z
  intro j
  change u (g (X j)) i = X j
  rw [hg,hx]

/-- Algebra of the union of graphs. Individual factors are
quotients even though the map into their product need not be
surjective at the special fibre. -/
theorem graph_components [Finite ι] (hi : Function.Injective u)
    {s : A} (hb : ∃ n, power_bound u.toRingHom (of I A s) n)
    (hs : ∀ i, u (of I A s) i ≠ 0) (hw : ∀ j, w j ∈ I)
    (hx : ∀ j i, u (of I A (w j)) i = X j) :
    (minimalPrimes (AdicCompletion I A) = Set.range (graph_kernel u.toRingHom)) ∧
      Function.Injective (graph_kernel u.toRingHom) ∧
      (⨅ i, graph_kernel u.toRingHom i) = ⊥ ∧
      (∀ i, Function.Surjective (fun x ↦ u x i)) ∧
      ∃ g : MvPowerSeries σ K →ₐ[K] AdicCompletion I A,
        (∀ j, g (X j) = of I A (w j)) ∧
        common_section u.toRingHom g.toRingHom ∧ g.toRingHom.Finite := by
  have : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _
  obtain ⟨n,hn⟩ := hb
  obtain ⟨hm,hd⟩ := graph_minimal_primes hi hn hs
  obtain ⟨g,hg,h⟩ := graph_section hw hx
  exact ⟨hm,hd,graph_intersection hi,h.surjective,g,hg,h,h.finite hi⟩

end BMSZ.Orbit.Eigenflag
