import CombUnipotent.LeviExtension.SliceFamily
import CombUnipotent.LeviExtension.ChartLayerSigned
import CombUnipotent.LeviExtension.UniformExponent
import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.SliceFamilyRead
import CombUnipotent.LeviExtension.SliceReadChart
import CombUnipotent.LeviExtension.SliceFamilySelect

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
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 470000

/-- Transfer a uniform local coefficient identity to every principal component. -/
theorem slice_component_sum
    (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hsize : 2 ≤ xs.sum)
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType Q ξ.dual 0)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hb : output hE.adapted.space (momentDescent xs j) ≤ Module.annihilator (Poly (middle Q E)) N)
    {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℂ) M] [Module (laurentRing hE s N) M]
      (ha : ∀ a : MvPolynomial ι ℂ, ∀ x : M, a • x =
        (laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)).toRingHom a • x)
      (P : Submodule (MvPolynomial ι ℂ) M)
    [Module.Finite (MvPolynomial ι ℂ) ↥P]
    (c : ILS → ℤ)
    (hch :
      ∀ (T : End ℂ V) (D : ILS) (ht : T ∈ Q.p)
        (hcol : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits Q T D),
        let B := image_completion T (momentDescent xs j) (finrank ℂ E) b
        let I := cartan_equations T (momentDescent xs j) (finrank ℂ E) b
        let a := image_class T (momentDescent xs j) (finrank ℂ E) b
        ∃ (r : ℕ) (g : MvPowerSeries (Option (Fin r)) ℂ →ₐ[ℂ] B)
          (w : ↥(orbit_directions Q T ⊓ Q.p) ≃ₗ[ℂ] (Fin r → ℂ))
          (p : Q.g × ℂ →ₗ[ℂ] ↥(orbit_directions Q T ⊓ Q.p))
          (W : Fin r → MvPolynomial ι ℂ),
          (∀ x : ↥(orbit_directions Q T ⊓ Q.p), p (⟨x.val,x.prop.2.1⟩,0) = x) ∧
          (∀ z : ℂ, p (0,z) = 0) ∧ linear_model b w p W ∧
          ((Ideal.Quotient.mk I).comp g.toRingHom).Finite ∧
          g (MvPowerSeries.X none) = a (matrixChartPolynomial b (matrixChartEntry Q.g none)) ∧
          (∀ i, g (MvPowerSeries.X (some i)) = a (W i)) ∧
          let δ := (image_class T (momentDescent xs j) (finrank ℂ E) b).comp (centeredChartShift b (⟨T,ht.1⟩,0))
          letI : Algebra (MvPolynomial ι ℂ) (B ⧸ I) := ((Ideal.Quotient.mk I).comp δ.toRingHom).toAlgebra
          letI : Module (MvPolynomial ι ℂ) (B ⧸ I) := Algebra.toModule
          (∀ x : (B ⧸ I) ⊗[MvPolynomial ι ℂ] ↥P,
            Ideal.Quotient.mk I (g (MvPowerSeries.X none)) • x = 0 → x = 0) ∧
          ∀ (K : Ideal (B ⧸ I)) (n : ℕ) (d : ℕ → ℕ),
          (let T₀ := (B ⧸ I) ⊗[MvPolynomial ι ℂ] ↥P
           K ^ n • (⊤ : Submodule (B ⧸ I)
              (T₀ ⧸ (Ideal.Quotient.mk I (g (MvPowerSeries.X none)) •
                (⊤ : Submodule (B ⧸ I) T₀)))) = ⊥) →
          let q := (Ideal.Quotient.mk I).comp g.toRingHom
          (∀ j < n, Nonempty (affine_layer_basis ↥P
            ((Ideal.Quotient.mk I).comp δ.toRingHom) (q.comp (orbit_section (Fin r)).toRingHom)
            (Ideal.Quotient.mk I (g (MvPowerSeries.X none))) K j (d j))) →
          ((∑ i ∈ Finset.range n, d i : ℕ) : ℤ) = c D) :
    ∀ (D : ILS)
        (J : Ideal (MvPolynomial ι ℂ)) [J.IsPrime]
        (z : MvPolynomial ι ℂ),
      J = principalEquations (signedValue (ys := (doubledOrbit ξ xs j)) (D := D) b) z →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀,
      ((∑ i ∈ Finset.range n, componentRank (MvPolynomial ι ℂ ⧸ J) ↥P (matrixChartPolynomial b (matrixChartEntry Q.g none)) (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ ↥E])) i : ℕ) : ℤ) = c D := by
  intro D J hJp z hJ
  obtain ⟨T₀, ht₀, hcol₀, hf₀, _, _⟩ :=
    slice_family_select (C := Q) b (doubledOrbit ξ xs j) D J z hJ 1
      (Ideal.IsPrime.one_notMem hJp)
  obtain ⟨n₀, hpos, hpow⟩ :=
    uniform_positive (uniform_double (b := b) (s := s) (hE := hE)
      h hp hsize hk hr hcol₀ ht₀ hs hb)
  refine ⟨n₀, hpos, ?_⟩
  intro n hle
  refine slice_family_read (M := ↥P) (C := Q) (E := E) (ξ := ξ) (xs := xs)
    (j := j) h hp hsize hk hr b D J z hJ n (c D) ?_
  intro T ht hcol hf
  exact slice_read_chart (M := M) (b := b) (hE := hE) (N := N) (s := s)
    (ξ := ξ) (xs := xs) (j := j) ht hs hb ha P n
    (uniform_exponent hpow hle) (c D) (hch T D ht hcol hf)

end BMSZ.Theory.LeviExtension.Effective
