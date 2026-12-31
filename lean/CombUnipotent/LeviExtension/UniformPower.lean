import CombUnipotent.LeviExtension.UniformDouble
import CombUnipotent.LeviExtension.UniformPositive
import CombUnipotent.LeviExtension.UniformCoordinate

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical TensorProduct
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open scoped Pointwise
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} {hE : Isotropic Q E} {s : Cover G Q}
    {N : Type} [AddCommGroup N] [Module (Poly (middle Q E)) N]
    {ι : Type} [Fintype ι] [DecidableEq ι] {b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {T : End ℂ V} {xs : DualPart} {ξ : Kind} {j : ℕ} {o : Bool}

/-- The exponent for a doubled stratum is independent of the lattice and of scalar extension. -/
theorem uniform_layer_power
    (h : Good ξ xs j)
    (hp : Partition (orthogonal ξ) xs)
    (hn : 2 ≤ xs.sum)
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType Q ξ.dual 0)
    (hc : HasColumns T (doubledOrbit ξ xs j))
    (ht : T ∈ Q.p)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hb : output hE.adapted.space (momentDescent xs j) ≤ Module.annihilator (Poly (middle Q E)) N) :
    ∃ n : ℕ, 0 < n ∧ ∀ {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℂ) M] [Module (laurentRing hE s N) M]
      (ha : ∀ a : MvPolynomial ι ℂ, ∀ x : M, a • x =
        (laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)).toRingHom a • x)
      (P : Submodule (MvPolynomial ι ℂ) M)
      {C : Type} [CommRing C] [Algebra (MvPolynomial ι ℂ) C]
      {z : C} (_ : z = algebraMap (MvPolynomial ι ℂ) C (matrixChartPolynomial b (matrixChartEntry Q.g none))),
      (Ideal.map (algebraMap (MvPolynomial ι ℂ) C)
        (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ E]))) ^ n •
        (⊤ : Submodule C ((C ⊗[MvPolynomial ι ℂ] ↥P) ⧸
          (z • (⊤ : Submodule C (C ⊗[MvPolynomial ι ℂ] ↥P))))) = ⊥ := by
  obtain ⟨n, hn', hi⟩ := uniform_positive
    (uniform_double (b := b) (s := s) (hE := hE) h hp hn hk hr hc ht hs hb)
  refine ⟨n, hn', ?_⟩
  intro M _ _ _ ha P C _ _ z hz
  exact uniform_coordinate ha hi P hz

end BMSZ.Theory.LeviExtension.Effective
