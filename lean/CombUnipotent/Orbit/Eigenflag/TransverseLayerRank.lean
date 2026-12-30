import CombUnipotent.Orbit.Eigenflag.OrbitAxes
import CombUnipotent.Orbit.Eigenflag.CentralLayerRank

/-! # Rank of the positive formal slice from the orbit filtration -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries Module
open scoped Pointwise TensorProduct

variable (α : Type) [Finite α] {A M : Type} [CommRing A] [AddCommGroup M]
    [Algebra (MvPowerSeries (Option α) ℂ) A] [Algebra (MvPowerSeries α ℂ) A]
    [Module (MvPowerSeries (Option α) ℂ) M] [Module (MvPowerSeries α ℂ) M] [Module A M]
    [IsScalarTower (MvPowerSeries (Option α) ℂ) A M]
    [IsScalarTower (MvPowerSeries α ℂ) A M]
    [Module.Finite (MvPowerSeries (Option α) ℂ) M] {z : A}

/-- On the standard positive power series ring, use the actual central
quotient and the field obtained after killing all orbit variables. -/
theorem transverse_layer_rank
    (hz : algebraMap (MvPowerSeries (Option α) ℂ) A (X none) = z)
    (hA : ∀ a, algebraMap (MvPowerSeries α ℂ) A a =
      algebraMap (MvPowerSeries (Option α) ℂ) A (orbit_section α a))
    (hr : ∀ x : M, z • x = 0 → x = 0)
    (J : Ideal A) (n : ℕ) (d : ℕ → ℕ)
    (hn : J ^ n • (⊤ : Submodule A (M ⧸ (z • (⊤ : Submodule A M)))) = ⊥)
    (b : let C := M ⧸ (z • (⊤ : Submodule A M))
      ∀ i < n, Nonempty (Basis (Fin (d i)) (MvPowerSeries α ℂ)
        (orbit_power (MvPowerSeries α ℂ) C J i ⧸
          (orbit_power (MvPowerSeries α ℂ) C J (i+1)).comap
            (orbit_power (MvPowerSeries α ℂ) C J i).subtype))) :
    letI := (transverse_series α).toAlgebra
    finrank (FractionRing (MvPowerSeries Unit ℂ))
      (FractionRing (MvPowerSeries Unit ℂ) ⊗[MvPowerSeries (Option α) ℂ] M) =
        ∑ i ∈ Finset.range n, d i := by
  let := (transverse_series α).toAlgebra
  obtain ⟨hg,_,hq⟩ := orbit_restriction_split α
  have hr' (x : M) (h : (X none : MvPowerSeries (Option α) ℂ) • x = 0) : x = 0 := by
    apply hr
    rw [← hz,IsScalarTower.algebraMap_smul]
    exact h
  exact central_layer_rank (orbit_restriction α).toRingHom (orbit_section α).toRingHom
    (fun x ↦ DFunLike.congr_fun hg x) hq hz hA (series_scalar_jacobson none)
    hr' J n d hn b (FractionRing (MvPowerSeries Unit ℂ))

end BMSZ.Orbit.Eigenflag
