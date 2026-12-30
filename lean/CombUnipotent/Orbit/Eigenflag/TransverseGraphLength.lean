import CombUnipotent.Orbit.Eigenflag.AffineGraphRank
import CombUnipotent.Orbit.Eigenflag.TransverseLayerRank

/-! # Orbit layer lengths on the affine localization -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module MvPowerSeries
open scoped Pointwise TensorProduct

variable (α : Type) [Finite α] {A B C P N ι : Type}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    [AddCommGroup P] [Module A P] [Module.Finite A P] [AddCommGroup N]
    [Module A N] [Module C N] [IsScalarTower A C N] [Fintype ι]

local notation "Fₛ" => FractionRing (MvPowerSeries Unit ℂ)

variable [Algebra (MvPowerSeries (Option α) ℂ) B] [Algebra (MvPowerSeries α ℂ) B]
    [Module.Finite (MvPowerSeries (Option α) ℂ) B]

set_option maxHeartbeats 1400000 in
/-- Filter the actual central quotient by the orbit ideal before taking
the ranks. The other side uses the given localized affine module and
the unique extensions of the graph characters. -/
theorem transverse_graph_length {s : A} {z : B}
    (hs : algebraMap A B s = z) (hz : algebraMap (MvPowerSeries (Option α) ℂ) B (X none) = z)
    (hB : ∀ a, algebraMap (MvPowerSeries α ℂ) B a =
      algebraMap (MvPowerSeries (Option α) ℂ) B (orbit_section α a))
    (hr : ∀ x : B ⊗[A] P, z • x = 0 → x = 0)
    (J : Ideal B) (n : ℕ) (d : ℕ → ℕ)
    (hn : let M := B ⊗[A] P
      J ^ n • (⊤ : Submodule B (M ⧸ (z • (⊤ : Submodule B M)))) = ⊥)
    (b : let M := B ⊗[A] P
      let Q := M ⧸ (z • (⊤ : Submodule B M))
      ∀ j < n, Nonempty (Basis (Fin (d j)) (MvPowerSeries α ℂ)
        (orbit_power (MvPowerSeries α ℂ) Q J j ⧸
          (orbit_power (MvPowerSeries α ℂ) Q J (j+1)).comap
            (orbit_power (MvPowerSeries α ℂ) Q J j).subtype)))
    [IsLocalization.Away s C] (f : P →ₗ[A] N)
    [IsLocalizedModule (Submonoid.powers s) f] :
    letI := (transverse_series α).toAlgebra
    ∀ e : Fₛ ⊗[MvPowerSeries (Option α) ℂ] B ≃ₐ[Fₛ] (ι → Fₛ), ∃ ψ : ι → C →+* Fₛ,
      (∀ i a, ψ i (algebraMap A C a) = e (1 ⊗ₜ[MvPowerSeries (Option α) ℂ] algebraMap A B a) i) ∧
      (∀ ψ' : ι → C →+* Fₛ,
        (∀ i a, ψ' i (algebraMap A C a) = e (1 ⊗ₜ[MvPowerSeries (Option α) ℂ] algebraMap A B a) i) → ψ' = ψ) ∧
      ∑ j ∈ Finset.range n, d j = ∑ i, puncture_rank N (ψ i) := by
  let _ := (transverse_series α).toAlgebra
  intro e
  have hu : algebraMap (MvPowerSeries (Option α) ℂ) Fₛ (X none) ≠ 0 := (transverse_series_values α).1
  obtain ⟨ψ, hψ, unique, he⟩ :=
    affine_graph_rank (C := C) e (hs.trans hz.symm) hu f
  let _ := affine_tensor_finite (A := A) (MvPowerSeries (Option α) ℂ) B P
  have h := transverse_layer_rank α hz hB hr J n d hn b
  exact ⟨ψ, hψ, unique, h.symm.trans he⟩

end BMSZ.Orbit.Eigenflag
