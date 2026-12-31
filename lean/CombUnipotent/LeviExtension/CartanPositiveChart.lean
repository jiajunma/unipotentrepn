import CombUnipotent.LeviExtension.CartanSeriesBranches
import CombUnipotent.LeviExtension.OrbitChartSection

/-! # Equip the actual signed formal branches with positive orbit coordinates and the fixed branch count -/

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
/-- Equip the actual signed formal branches with positive orbit coordinates and the fixed branch count. -/
theorem cartan_positive_chart (hr : RowType C s 0) (hp : Permitted s k E)
    (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E))) (hf : Fits C T D) :
    let B := image_completion T (cols E) k b
    let a := image_class T (cols E) k b
    let t := matrixChartPolynomial b (matrixChartEntry C.g none)
    let I := cartan_equations T (cols E) k b
    ∃ (n : ℕ)
      (w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (Fin n → ℂ))
      (e : (↥(orbit_directions C T ⊓ C.p) × ℂ) ≃ₗ[ℂ] (Option (Fin n) → ℂ))
      (p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p))
      (W : Fin n → MvPolynomial ι ℂ)
      (J : Type) (_ : Fintype J)
      (v : B →ₐ[ℂ] (J → MvPowerSeries (Option (Fin n)) ℂ))
      (g : MvPowerSeries (Option (Fin n)) ℂ →ₐ[ℂ] B) (r : ℕ),
      (∀ y : ↥(orbit_directions C T ⊓ C.p) × ℂ, ∀ i : Option (Fin n), e y i = i.elim y.2 (w y.1)) ∧
      (∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val,x.prop.2.1⟩,0) = x) ∧
      (∀ z : ℂ, p (0,z) = 0) ∧ linear_model b w p W ∧
      Fintype.card J =
        (if exceptional (orthogonal s) k (cols E) then
          (if value D.unmark (position (cols E) k) = eqPair 1 then 2 else 0) else 1) ∧
      I ≤ RingHom.ker v.toRingHom ∧ common_section v.toRingHom g.toRingHom ∧
      power_bound v.toRingHom (g (MvPowerSeries.X none)) r ∧
      (∀ y, v y = 0 → (g (MvPowerSeries.X none)) ^ (r+r) * y ∈ I) ∧
      ((Ideal.Quotient.mk I).comp g.toRingHom).Finite ∧
      g (MvPowerSeries.X none) = a t ∧
      ∀ i, g (MvPowerSeries.X (some i)) = a (W i) := by
  obtain ⟨n, m, q, u, W, J, instJ, v, g, r, hq, hqu, hpos, hneg, hW, hWt,
    hcard, hI, hcommon, hpower, hnil, hfinite, htime, hlast⟩ :=
    cartan_series_branches b hr hp ht hc hf
  letI : Fintype J := instJ
  obtain ⟨w, e, p, he, hp1, hp2, hlin⟩ :=
    orbit_chart_section C T u q ht hq hpos hneg b W hW
  exact ⟨n, w, e, p, fun i => W (some (Sum.inl i)), J, instJ, v, g, r,
    he, hp1, hp2, hlin, hcard, hI, hcommon, hpower, hnil, hfinite, htime, hlast⟩

end BMSZ.Theory.LeviExtension.Effective
