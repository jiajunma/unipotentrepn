import CombUnipotent.Analysis.SchwartzLocalization
import CombUnipotent.Analysis.OpenCellGeometryKernelTensor

/-! # Decay of the analysis coefficients and growth of the synthesizing vectors -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

open OpenCell.Kernel OpenCell.Frechet FourierTransform
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def amplitude (g f : 𝓢(V,ℂ)) (p : V × V) := 𝓕 (window g f p.1) p.2

theorem amplitude_cont (g f : 𝓢(V,ℂ)) : Continuous (amplitude g f) := by
  exact ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ V ℂ).continuous.comp
    ((fourierCLM ℂ 𝓢(V,ℂ)).continuous.comp ((continuous_window g f).comp
      (continuous_fst (Y := V))))).eval continuous_snd

theorem amplitude_bound (g : 𝓢(V,ℂ)) (k : ℕ) :
    ∃ q : Seminorm ℂ 𝓢(V,ℂ), Continuous q ∧
      ∀ f p, wt p ^ k * ‖amplitude g f p‖ ≤ q f := by
  let T := fourierCLM ℂ 𝓢(V,ℂ)
  obtain ⟨q,hq,h⟩ := window_estimate g k ((jet k 0).comp T.toLinearMap)
    ((continuous_jet _ _).comp T.continuous)
  refine ⟨q,hq,fun f p ↦ le_trans ?_ (h p.1 f)⟩
  have h₁ : wt p ≤ wt p.1 * wt p.2 := by
    unfold wt; rw [Prod.norm_def,add_max]
    exact max_le (le_mul_of_one_le_right (wt_pos p.1).le (wt_one p.2))
      (le_mul_of_one_le_left (wt_pos p.2).le (wt_one p.1))
  have h₂ := jet_le (T (window g f p.1)) p.2 k 0
  rw [norm_iteratedFDeriv_zero] at h₂
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wt_pos p).le h₁ k)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (pow_nonneg (wt_pos p.1).le _)

def packet (g : 𝓢(V,ℂ)) (p : V × V) := modulate p.2 (shift p.1 g)

theorem packet_apply (g : 𝓢(V,ℂ)) (p : V × V) (x : V) :
    packet g p x = OpenCell.Kernel.phase p.2 x * g (x-p.1) := by
  rw [packet,modulate_apply,shift_apply]

variable {D F : Type} [NormedAddCommGroup D] [AddCommGroup F] [Module ℂ F]
  [TopologicalSpace F]

structure Polynomial (A : D → F) : Prop where
  continuous : Continuous A
  bound : ∀ p : Seminorm ℂ F, Continuous p →
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, p (A x) ≤ C * wt x^k

theorem packet_poly (g : 𝓢(V,ℂ)) : Polynomial (packet g) := by
  have h₁ : Continuous (fun z : V × V ↦ (z.2,shift z.1 g)) :=
    continuous_snd.prodMk ((continuous_shift g).comp continuous_fst)
  have h₂ := (modulate_continuous (V := V)).comp h₁
  refine ⟨h₂,fun p hp ↦ ?_⟩
  obtain ⟨k,r,hr,he⟩ := modulate_bound p hp
  obtain ⟨n,s,_,hs⟩ := shift_bound r hr
  refine ⟨k+n,s g,apply_nonneg _ _,fun x ↦ ?_⟩
  have h₁ : wt x.1 ≤ wt x := add_le_add_right (norm_fst_le x) _
  have h₂ : wt x.2 ≤ wt x := add_le_add_right (norm_snd_le x) _
  refine (he x.2 (shift x.1 g)).trans ((mul_le_mul_of_nonneg_left (hs x.1 g) (pow_nonneg
    (wt_pos x.2).le _)).trans ?_)
  rw [← mul_assoc,mul_comm _ (s g),pow_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (wt_pos _).le h₂ _)
    (pow_le_pow_left₀ (wt_pos _).le h₁ _) (pow_nonneg (wt_pos _).le _)
      (pow_nonneg (wt_pos _).le _)) (apply_nonneg _ _)

end BMSZ.Analysis.Heisenberg.Kernel
