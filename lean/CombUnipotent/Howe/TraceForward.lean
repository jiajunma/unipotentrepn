import CombUnipotent.Howe.TraceDistribution

/-!
# Forward Fourier tests and their derivatives

Changing from inverse to forward Fourier tests reflects the frequency.
This also fixes the sign in the derivative on the transformed side.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Heisenberg.Fourier FourierTransform
open Filter Topology
open scoped Classical SchwartzMap LineDeriv InnerProductSpace

variable {n : ℕ}

theorem raw_twice (φ : 𝓢(Box n, ℂ)) (ξ : Box n) :
    raw n (raw n φ) ξ = φ (-ξ) := by
  have he : lift n (raw n φ) = 𝓕 (lift n φ) :=
    (lift n).apply_symm_apply _
  let y := (forget n).symm ξ
  have h : 𝓕⁻ (𝓕 (lift n φ)) (-y) = lift n φ (-y) := by rw [fourierInv_fourier_eq]
  rw [SchwartzMap.fourierInv_apply_eq] at h
  change 𝓕 (𝓕 (lift n φ)) (- -y) = φ (forget n (-y)) at h
  rw [neg_neg,map_neg,show forget n y = ξ from (forget n).apply_symm_apply _] at h
  change 𝓕 (lift n (raw n φ)) y = _
  rwa [he]

theorem derivative_raw_of_eq (φ ψ : 𝓢(Box n, ℂ)) (j : Fin n)
    (h : ∀ ξ, ψ ξ = phase * ξ j * φ ξ) :
    ∂_{axis j} (raw n φ) = raw n ψ := by
  apply (raw n).injective
  ext ξ
  rw [raw_derivative,raw_twice,raw_twice,h,Pi.neg_apply,Complex.ofReal_neg,phase,neg_mul_neg]

theorem derivative_raw (φ : 𝓢(Box n, ℂ)) (j : Fin n) :
    ∂_{axis j} (raw n φ) =
      raw n (phase • SchwartzMap.smulLeftCLM ℂ (fun ξ : Box n ↦ ξ j) φ) := by
  apply derivative_raw_of_eq
  intro ξ
  have hg : Function.HasTemperateGrowth (fun ξ : Box n ↦ ξ j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasTemperateGrowth
  rw [smul_apply,SchwartzMap.smulLeftCLM_apply_apply hg,Complex.real_smul,smul_eq_mul,mul_assoc]

theorem reflected_spectrum (M : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ) {ξ : Box n}
    (h : ∀ U ∈ 𝓝 ξ, ∃ ψ : 𝓢(Box n, ℂ), tsupport ψ ⊆ U ∧ M (raw n ψ) ≠ 0) :
    -ξ ∈ localSpectrum M := by
  rw [spectrum_eq,Distribution.mem_dsupport_iff_forall_exists_ne]
  intro U hu ho
  obtain ⟨ψ,hψ,hne⟩ := h (Neg.neg ⁻¹' U) ((ho.preimage continuous_neg).mem_nhds hu)
  refine ⟨raw n (raw n ψ),?_,by rwa [on_raw]⟩
  have hs : tsupport (raw n (raw n ψ)) ⊆ Neg.neg ⁻¹' tsupport ψ := by
    apply closure_minimal _ ((isClosed_tsupport ψ).preimage continuous_neg)
    intro u hne
    exact subset_closure (show ψ (-u) ≠ 0 from by rwa [← raw_twice])
  intro u hu'
  have hx : - -u ∈ U := hψ (hs hu')
  rwa [neg_neg] at hx

end BMSZ.Howe.Scale
