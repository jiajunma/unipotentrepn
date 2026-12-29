import CombUnipotent.Howe.TraceDistribution

/-!
# Detection by a point of the Fourier support

A finite cover of the support gives a sum of nonnegative smooth
cutoffs. Divide once by this sum and split the compact test into
the corresponding local tests.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Heisenberg.Fourier FourierTransform
open Filter Topology
open scoped Classical SchwartzMap LineDeriv InnerProductSpace

variable {n : ℕ}
open scoped ContDiff
open Finset

theorem compact_test_zero (T : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ)
    (φ : 𝓢(Box n, ℂ)) (hφ : HasCompactSupport φ)
    (hv : ∀ ξ ∈ tsupport φ, ∃ U ∈ 𝓝 ξ, Distribution.IsVanishingOn T U) : T φ = 0 := by
  let K := tsupport φ
  choose U hu ht using fun i : K ↦ hv i.val i.prop
  choose b hb hc hd hn hx using fun i ↦ exists_contDiff_tsupport_subset (n := ⊤) (hu i)
  let A (i : K) := {x | b i x ≠ 0}
  have ho (i) : IsOpen (A i) := isOpen_ne_fun (hd i).continuous continuous_const
  have hs : K ⊆ ⋃ i, A i := by
    intro x h
    exact Set.mem_iUnion.mpr ⟨⟨x,h⟩,(hx ⟨x,h⟩).trans_ne one_ne_zero⟩
  obtain ⟨J,hJ⟩ := hφ.elim_finite_subcover A ho hs
  let p (x : Box n) : ℂ := ∑ i ∈ J, (b i x : ℂ)
  have hp : ContDiff ℝ ∞ p := ContDiff.sum fun i _ ↦
    Complex.ofRealCLM.contDiff.comp (hd i)
  have he (x : Box n) (h : x ∈ tsupport φ) : p x ≠ 0 := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hJ h)
    obtain ⟨hi,hx⟩ := Set.mem_iUnion.mp hi
    have hn' (j : K) : 0 ≤ b j x := (hn j (Set.mem_range_self x)).1
    have hp' : 0 < ∑ j ∈ J, b j x :=
      (lt_of_le_of_ne (hn' i) (Ne.symm hx)).trans_le
        (single_le_sum (f := fun j ↦ b j x) (fun j _ ↦ hn' j) hi)
    rw [show p x = ((∑ i ∈ J, b i x : ℝ) : ℂ) from (Complex.ofReal_sum ..).symm]
    exact Complex.ofReal_ne_zero.mpr hp'.ne'
  obtain ⟨ψ,hψ,_,heq⟩ := test_division hp φ hφ he
  let q (i : K) (x : Box n) := (b i x : ℂ) * ψ x
  have hq (i) : HasCompactSupport (q i) := hψ.mul_left (f := fun x ↦ (b i x : ℂ))
  have hqd (i) : ContDiff ℝ ∞ (q i) :=
    (Complex.ofRealCLM.contDiff.comp (hd i)).mul (ψ.smooth ⊤)
  let u (i : K) := (hq i).toSchwartzMap (hqd i)
  have hzero (i : K) : T (u i) = 0 := by
    apply ht i
    refine Set.Subset.trans (closure_mono ?_) (hb i)
    intro x h hzero
    exact h (show (b i x : ℂ) * ψ x = 0 by rw [show b i x = 0 from hzero,
      Complex.ofReal_zero,zero_mul])
  have hsum : φ = ∑ i ∈ J, u i := by
    ext x
    rw [sum_apply,← heq]
    unfold p
    rw [sum_mul]
    rfl
  rw [hsum,map_sum]
  exact sum_eq_zero fun i _ ↦ hzero i

theorem spectrum_witness (M : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ)
    (φ : 𝓢(Box n, ℂ)) (hφ : HasCompactSupport φ) (h : onFrequencies M φ ≠ 0) :
    ∃ ξ ∈ tsupport φ, ξ ∈ localSpectrum M := by
  by_contra! he
  apply h
  apply compact_test_zero _ _ hφ
  intro ξ hx
  have hne := he ξ hx
  rw [spectrum_eq,Distribution.notMem_dsupport_iff] at hne
  obtain ⟨U,hU,ho,hξ⟩ := hne
  exact ⟨U,ho.mem_nhds hξ,hU⟩

theorem spectrum_nonempty (M : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ)
    (hc : Continuous M) (h : M ≠ 0) : (localSpectrum M).Nonempty := by
  obtain ⟨φ,hφ,hne⟩ := compact_frequency_witness M hc h
  obtain ⟨ξ,_,hξ⟩ := spectrum_witness M φ hφ hne
  exact ⟨ξ,hξ⟩

end BMSZ.Howe.Scale
