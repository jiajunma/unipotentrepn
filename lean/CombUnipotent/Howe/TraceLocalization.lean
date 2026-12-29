import CombUnipotent.Howe.TraceLimit

/-!
# Fourier localization for limits of ordered words

The result uses only convergence on individual words. All of the
differential operators on tests are specified by their Fourier
multipliers, so either realization of the product chart can be used.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Heisenberg.Fourier FourierTransform
open Filter Topology
open scoped Classical SchwartzMap LineDeriv InnerProductSpace

variable {n : ℕ}
open Finset
open scoped ContDiff

def frequencies (ξ : Box n) : Fin n → ℂ := fun i ↦ phase * ξ i

theorem smooth_evalList (w : List (Fin n)) :
    ContDiff ℝ ∞ (fun ξ : Box n ↦ evalList (frequencies ξ) w) := by
  induction w with
  | nil => exact contDiff_const
  | cons j w ih =>
    simp only [evalList]
    exact ih.mul (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j)))

variable {A : Type} [Ring A] [Algebra ℂ A] {D : Fin n → A}
  {p : (Fin n → ℂ) → ℂ} {m : ℕ}

theorem Expansion.smooth {T : A} (h : Expansion D m T p) :
    ContDiff ℝ ∞ (fun ξ : Box n ↦ p (frequencies ξ)) := by
  obtain ⟨I,d,w,k,_,_,he⟩ := h
  simp only [he]
  apply ContDiff.sum
  intro i _
  split_ifs
  · exact contDiff_const.mul (smooth_evalList _)
  exact contDiff_const

variable {κ : Type*} {l : Filter κ} [l.NeBot] {r : κ → ℂ}
  (L : κ → 𝓢(Box n, ℂ) → A →ₗ[ℂ] ℂ)
  (M : 𝓢(Box n, ℂ) →ₗ[ℂ] ℂ)
  (B : List (Fin n) → 𝓢(Box n, ℂ) → 𝓢(Box n, ℂ))
  (hr : Tendsto r l (𝓝 0))
  (hb : ∀ w φ ξ, raw n (B w φ) ξ = evalList (frequencies ξ) w * raw n φ ξ)
  (hu : ∀ w φ, Tendsto (fun i ↦ r i ^ w.length * L i φ (evalList D w)) l (𝓝 (M (B w φ))))

include hr hb hu in
theorem Expansion.limit (h : Expansion D m 0 p) (φ : 𝓢(Box n, ℂ)) :
    ∃ ψ : 𝓢(Box n, ℂ), M ψ = 0 ∧ ∀ ξ, raw n ψ ξ = p (frequencies ξ) * raw n φ ξ := by
  obtain ⟨I,d,w,k,hw,he,hp⟩ := h
  refine ⟨_,limit_words hr (fun i ↦ L i φ) M (fun v ↦ B v φ) (fun v ↦ hu v φ)
    w k hw he,fun ξ ↦ ?_⟩
  rw [hp,sum_mul,map_sum]
  simp only [sum_apply]
  apply sum_congr rfl
  intro i _
  split_ifs
  · rw [map_smul,smul_apply,smul_eq_mul,hb,mul_assoc]
  rw [map_zero,zero_apply,zero_mul]

include hr hb hu in
theorem Expansion.localized (h : Expansion D m 0 p)
    (φ : 𝓢(Box n, ℂ)) (hφ : HasCompactSupport (raw n φ))
    (hn : ∀ ξ ∈ tsupport (raw n φ), p (frequencies ξ) ≠ 0) :
    M φ = 0 := by
  obtain ⟨ψ,hψ⟩ := spectral_division h.smooth φ hφ hn
  obtain ⟨u,hu',he⟩ := h.limit L M B hr hb hu ψ
  have hh : u = φ := (raw n).injective (SchwartzMap.ext fun ξ ↦ (he ξ).trans (hψ ξ))
  rwa [hh] at hu'

end BMSZ.Howe.Scale
