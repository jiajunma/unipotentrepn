import CombUnipotent.LeviExtension.CartanSeriesGraph
import CombUnipotent.Orbit.Eigenflag.SignedAffineLength
import CombUnipotent.Orbit.Eigenflag.SignedTerms
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.MatrixChartEntry

/-! # Construct the signed Cartan comparison retaining the equivariant projection, its splitting, the signed orbit coordinates and the actual fixed graph count -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open BMSZ BMSZ.Orbit ClassicalSpace Levi MvPolynomial
open ClassicalSpace.PolarOrbit SYD BMSZ.Analysis

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : Module.End ℂ V} {k : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {s : Kind} {E : SYD} {D : ILS}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Construct the signed Cartan comparison retaining the equivariant projection, its splitting, the signed orbit coordinates and the actual fixed graph count. -/
theorem cartan_series_branches (hr : RowType C s 0) (hp : Permitted s k E)
    (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E))) (hf : Fits C T D) :
    let B := image_completion T (cols E) k b
    let a := image_class T (cols E) k b
    let t := matrixChartPolynomial b (matrixChartEntry C.g none)
    let I := cartan_equations T (cols E) k b
    ∃ (n m : ℕ) (q : C.g →ₗ[ℂ] orbit_directions C T)
      (u : orbit_directions C T ≃ₗ[ℂ] (Fin n ⊕ Fin m → ℂ))
      (W : Option (Fin n ⊕ Fin m) → MvPolynomial ι ℂ)
      (J : Type) (_ : Fintype J)
      (v : B →ₐ[ℂ] (J → MvPowerSeries (Option (Fin n)) ℂ))
      (g : MvPowerSeries (Option (Fin n)) ℂ →ₐ[ℂ] B) (r : ℕ),
      (∀ x : orbit_directions C T, q ⟨x,directions_le ht.1 x.prop⟩ = x) ∧
      (∀ y : C.g, q (cartan_matrix C y) = cartan_orbit ht (q y)) ∧
      (∀ x i, u (cartan_orbit ht x) (Sum.inl i) = u x (Sum.inl i)) ∧
      (∀ x j, u (cartan_orbit ht x) (Sum.inr j) = -u x (Sum.inr j)) ∧
      linear_model b (parameter_coordinates u) (orbit_base_projection q) W ∧
      W none = t ∧
      Fintype.card J =
        (if exceptional (orthogonal s) k (cols E) then
          (if value D.unmark (position (cols E) k) = eqPair 1 then 2 else 0) else 1) ∧
      I ≤ RingHom.ker v.toRingHom ∧ common_section v.toRingHom g.toRingHom ∧
      power_bound v.toRingHom (g (MvPowerSeries.X none)) r ∧
      (∀ y, v y = 0 → (g (MvPowerSeries.X none)) ^ (r+r) * y ∈ I) ∧
      ((Ideal.Quotient.mk I).comp g.toRingHom).Finite ∧
      g (MvPowerSeries.X none) = a t ∧
      ∀ w, g (MvPowerSeries.X (some w)) = a (W (some (Sum.inl w))) := by
  dsimp only
  let t := matrixChartPolynomial b (matrixChartEntry C.g none)
  have hs : ∀ y, aeval (b y) t = y.2 :=
    fun y => matrix_chart_entry_eval b (matrixChartEntry C.g none) y
  obtain ⟨e, ha, π, hinv, hπ⟩ := completed_cartan (cols E) k b ht
  obtain ⟨q, hq, hi⟩ := equivariant_orbit_projection ht
  obtain ⟨n, m, u, hpos, hneg⟩ := split_orbit_coordinates ht
  obtain ⟨W, hw⟩ :=
    linear_model_exists b (parameter_coordinates u) (orbit_base_projection q)
  have h₀ := (base_model_scalar hw hs).symm
  obtain ⟨v, hv⟩ := local_branches_in_coordinates
    hp.typed.partition hp.positive (permitted_second hp) hr.sign ht.1 hc hq hw
  rw [h₀] at hv
  obtain ⟨_, hP, hN⟩ := signed_linear_model ht hi hpos hneg hw
  have h₁ := congrArg (image_class T (cols E) k b) h₀
  have := (central_planes_nonempty_finite hp.typed.partition hp.positive
    (permitted_second hp) hr.sign ht.1 hc).2
  have := graph_noetherian hv
  obtain ⟨L, r, g, hb, hI, hres, hcs, hfin, hz, hgW⟩ :=
    cartan_series_graph (e := e.toAlgHom) (π := π) (v := v)
      (w := fun i => image_class T (cols E) k b (W i))
      (s := image_class T (cols E) k b t)
      hv hπ h₁ (ha.scalar hs)
      (by
        intro i
        change e (image_class T (cols E) k b (W (some (Sum.inl i)))) = _
        rw [ha.2, hP])
      (by
        intro j
        change e (image_class T (cols E) k b (W (some (Sum.inr j)))) = _
        rw [ha.2, hN, map_neg])
  have : Finite (minimalPrimes (image_completion T (cols E) k b)) :=
    Finite.of_equiv _ L.symm
  letI fin := Fintype.ofFinite {p // π p = p}
  refine ⟨n, m, q, u, W, {p // π p = p}, fin,
    positive_branches v L π, g, r, hq, hi, hpos, hneg, hw, h₀,
    ?_, ?_, hcs, ?_, ?_, ?_, ?_, ?_⟩
  · have hcard := fixed_prime_count hr hp ht hc hf ha hπ
    rw [Set.ncard_ofPred, Nat.card_eq_fintype_card] at hcard
    exact hcard
  · rw [cartan_equations_eq ha]
    exact hI
  · rw [hz]
    exact hb
  · intro y hy
    rw [cartan_equations_eq ha, hz]
    exact hres y hy
  · rw [cartan_equations_eq ha]
    exact hfin
  · exact hz
  · intro i
    exact hgW i

end BMSZ.Theory.LeviExtension.Effective
