import CombUnipotent.Orbit.Eigenflag.GraphsOfFinite

/-! # The data of a finite union of graphs in common coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  {ι σ : Type*}

/-- A finite union of formal graphs in common coordinates.
The graph kernels are labelled by the actual points of the fibre.
The common section and the denominator bound retain the integral
information before inverting the parameter. -/
structure GraphFamily (v : A →ₐ[K] (ι → MvPowerSeries σ K)) (w : σ → A) (s : A) : Prop where
  coordinates : ∀ j i, v (w j) i = MvPowerSeries.X j
  injective : Function.Injective v
  bounded : ∃ n, power_bound v.toRingHom s n
  away : Function.Bijective (Localization.awayMap v.toRingHom s)
  primes : minimalPrimes A = Set.range (graph_kernel v.toRingHom)
  distinct : Function.Injective (graph_kernel v.toRingHom)
  intersection : (⨅ i, graph_kernel v.toRingHom i) = ⊥
  onto : ∀ i, Function.Surjective (fun a ↦ v a i)
  finite_section : ∃ g : MvPowerSeries σ K →ₐ[K] A,
    (∀ j, g (MvPowerSeries.X j) = w j) ∧
    common_section v.toRingHom g.toRingHom ∧ g.toRingHom.Finite

theorem graph_family [Finite σ] [Finite ι] {I : Ideal A}
    {v : AdicCompletion I A →ₐ[K] (ι → MvPowerSeries σ K)} {w : σ → A}
    (hi : Function.Injective v) (j : σ)
    (hb : ∃ n, power_bound v.toRingHom (of I A (w j)) n)
    (hw : ∀ i, w i ∈ I)
    (hx : ∀ i P, v (of I A (w i)) P = MvPowerSeries.X i) :
    GraphFamily v (fun i ↦ of I A (w i)) (of I A (w j)) := by
  have hs (P) : v (of I A (w j)) P ≠ 0 := by
    classical
    rw [hx]
    intro hz
    have ha := congrArg (MvPowerSeries.coeff (Finsupp.single j 1)) hz
    simp [MvPowerSeries.coeff_X] at ha
  obtain ⟨hm,hd,hz,ho,hf⟩ := graph_components hi hb hs hw hx
  obtain ⟨n,hn⟩ := hb
  exact ⟨hx,hi,⟨n,hn⟩,hn.bijective_away hi,hm,hd,hz,ho,hf⟩

end BMSZ.Orbit.Eigenflag
