import CombUnipotent.Orbit.Eigenflag.CentralQuotientKernel
import CombUnipotent.Orbit.Eigenflag.CentralQuotientScalar
import CombUnipotent.Orbit.Eigenflag.CentralLiftBasis
import CombUnipotent.Orbit.Eigenflag.OrbitPowerBasis
import CombUnipotent.Orbit.Eigenflag.ScalarBasisDimension

/-! # Rank over the generic slice from the actual reduction by the parameter -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module
open scoped Pointwise TensorProduct

variable {R S A M : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] [AddCommGroup M]
    [Module R M] [Module S M] [Module A M]
    [IsScalarTower R A M] [IsScalarTower S A M]
    {s : R} {z : A} (q : R →+* S) (g : S →+* R)

/-- The actual quotient map is semilinear over the coordinate restriction. -/
theorem central_scalar_action (hsec : ∀ x, q (g x) = x)
    (hker : ∀ x, q x = 0 ↔ s ∣ x) (hz : algebraMap R A s = z)
    (hA : ∀ a, algebraMap S A a = algebraMap R A (g a))
    (r : R) (x : M) :
    (z • (⊤ : Submodule A M)).mkQ (r • x) =
      q r • (z • (⊤ : Submodule A M)).mkQ x := by
  have h : s ∣ r - g (q r) := (hker _).mp (by rw [map_sub,hsec,sub_self])
  have h' := map_dvd (algebraMap R A) h
  rw [map_sub,hz,← hA] at h'
  have e := central_quotient_scalar z x _ _ h'
  rw [map_smul,map_smul,← map_smul] at e
  rw [IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul] at e
  exact e

/-- The layer ranks on the scalar quotient give the rank after every
map to a field. No model of the central module or choice of lifts is input. -/
theorem central_layer_rank [IsNoetherianRing R] [Module.Finite R M]
    (hsec : ∀ x, q (g x) = x) (hker : ∀ x, q x = 0 ↔ s ∣ x)
    (hz : algebraMap R A s = z) (hA : ∀ a, algebraMap S A a = algebraMap R A (g a))
    (hs : s ∈ Ideal.jacobson ⊥) (hr : ∀ x : M, s • x = 0 → x = 0)
    (J : Ideal A) (n : ℕ) (d : ℕ → ℕ)
    (hn : J ^ n • (⊤ : Submodule A (M ⧸ (z • (⊤ : Submodule A M)))) = ⊥)
    (b : let C := M ⧸ (z • (⊤ : Submodule A M))
      ∀ i < n, Nonempty (Basis (Fin (d i)) S (orbit_power S C J i ⧸
        (orbit_power S C J (i+1)).comap (orbit_power S C J i).subtype)))
    (K : Type) [Field K] [Algebra R K] :
    finrank K (K ⊗[R] M) = ∑ i ∈ Finset.range n, d i := by
  let L : Submodule A M := z • ⊤
  obtain ⟨B⟩ := orbit_power_basis S (M ⧸ L) J n d hn b
  obtain ⟨v,hv⟩ := central_lift_basis z B
  have hred (y : M) : L.mkQ y = 0 ↔ ∃ x, y = s • x := by
    refine (central_quotient_kernel z y).trans ?_
    simp only [← hz,IsScalarTower.algebraMap_smul]
  have h := scalar_basis_dimension K q (fun x ↦ ⟨g x,hsec x⟩) hker hs le_rfl hr
    L.mkQ.toAddMonoidHom (central_scalar_action q g hsec hker hz hA) hred B v hv
  rwa [Fintype.card_fin] at h

end BMSZ.Orbit.Eigenflag
