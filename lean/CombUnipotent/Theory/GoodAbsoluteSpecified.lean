import CombUnipotent.Theory.GoodAbsoluteHaar

/-! # Haar estimates for the pairing actually used in (6.8) -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

variable {S A : ClassicalGroup} {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
    {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] {μ θ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
    (D : DualPair S.native.defining A.native.defining Ω)
    (hd : A.sig.kind = S.sig.kind.dual) (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)

include D hd hπ hb

/-- Directly at the four variables of (6.7), including joint continuity.
Only the input coefficient bound, the oscillator and strict convergence enter. -/
theorem convergence (hθ : θ < first S.sig A.sig μ) :
    (∀ x y u v, Integrable (fun g ↦ J (π g x) u *
      ((Real.exp (A.sig.kind.alpha * θ * radius A g) : ℂ) * Ω.coeff (1,g) y v)) A.dg) ∧
    Continuous fun z : (E × Model l) × V × Model l ↦ ∫ g, J (π g z.1.1) z.2.1 *
      ((Real.exp (A.sig.kind.alpha * θ * radius A g) : ℂ) *
        Ω.coeff (1,g) z.1.2 z.2.2) ∂A.dg := by
  obtain ⟨_,_,_,_,⟨M⟩⟩ := weighted D hd hπ hb hθ
  exact ⟨M.integrable,M.continuous_four⟩

variable {p : Seminorm ℂ (CompletedTensor E (Model l))}
    {q : Seminorm ℂ (CompletedTensor V (Model l))} {c : ℝ}
    (I : MatrixIntegral A.dg (coefficients π J) (fun g ↦ Ω.coeff (1,g)) p q c)

theorem specified (hθ : θ < first S.sig A.sig μ) :
    Nonempty (Estimate A.dg (radius A) (A.sig.kind.alpha * θ) I.integrand) := by
  obtain ⟨_,_,_,hc,⟨M⟩⟩ := weighted D hd hπ hb hθ
  exact ⟨estimate I M hc⟩

theorem uniform_tail (hθ : θ < first S.sig A.sig μ) (h₀ : 0 ≤ θ) :
    ∃ H : Estimate A.dg (radius A) (A.sig.kind.alpha * θ) I.integrand,
      ∀ x y R, (∫ g in {g | R ≤ radius A g}, ‖I.integrand g x y‖ ∂A.dg) ≤
        Real.exp (-(A.sig.kind.alpha * θ) * R) * (H.c * H.p x * H.q y) := by
  obtain ⟨H⟩ := specified D hd hπ hb I hθ
  exact ⟨H,H.tail (radius_continuous A).measurable
    (mul_nonneg (div_nonneg (Data.mult_pos _).le (by norm_num)) h₀)⟩

end BMSZ.Theory.GoodAbsolute
