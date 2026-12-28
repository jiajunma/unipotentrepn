import CombUnipotent.Theory.GoodAbsoluteTwist
import CombUnipotent.Analysis.IntegralTenIntegrate

/-! # The integral of (3.16) for the actual descended representation -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

variable {S A : Stage} {x : ℕ} {X : Smooth A} (T : Theta S X x)
    (b : Witness X) (M : T.Integral b)

/-- No positivity argument, second descent or principal series is needed
to construct this integral. -/
theorem step : ∃ I : T.Integral b, 0 < I.c ∧ Moments S A x 0 I.matrix.integrand := by
  obtain ⟨p,q,c,I,hc,hh⟩ := row T.descent (e := 0) (.inl rfl) (by simp)
    T.pair T.descent.dual (T.before.strong X.π X.strong) (T.bound_input b)
  exact ⟨⟨p,q,c,I⟩,hc,hh⟩

/-- The same conclusion for a pairing selected by doubling. -/
theorem selected : Moments S A x 0 M.matrix.integrand :=
  moments T.descent (.inl rfl) (by simp) T.pair T.descent.dual
    (T.before.strong X.π X.strong) (T.bound_input b) M.matrix

theorem before (θ : ℝ) (hθ : Admissible S A x θ) :
    ∃ p q c, ∃ I : MatrixIntegral A.dg (coefficients X.π b.pair)
      (fun g ↦ T.Ω.coeff (1,g)) p q c,
      ∃ H : Estimate A.dg (radius A.toClassicalGroup) (A.sig.kind.alpha * θ) I.integrand,
      ∀ z w, (∫ g, Real.exp (A.sig.kind.alpha * θ * radius A.toClassicalGroup g) *
        ‖M.matrix.integrand g z w‖ ∂A.dg) ≤ H.c * H.p z * H.q w := by
  obtain ⟨p,q,c,I,_,h⟩ := row T.descent (e := 0) (.inl rfl) (by simp)
    T.pair T.descent.dual X.strong b.bound
  obtain ⟨H⟩ := h θ (by simpa using hθ)
  exact ⟨p,q,c,I,H,(twistEstimate T.before I M.matrix H).bound⟩

theorem bm (ha : A.sig.kind = .B) {η : ℝ} (hη : η < 1) :
    Nonempty (Estimate A.dg (radius A.toClassicalGroup) η M.matrix.integrand) := by
  have hs : S.sig.kind = .M := by
    have h := T.descent.dual
    rw [ha] at h
    cases e : S.sig.kind <;> rw [e] at h <;> simp [Kind.dual] at h ⊢
  have hθ : Admissible S A x (2 * η + 0) :=
    below T.descent (by rw [hs]; norm_num [Kind.delta,Kind.mult]; linarith)
  have h := selected T b M (2 * η) hθ
  rwa [show A.sig.kind.alpha * (2 * η) = η by rw [ha]; unfold Kind.alpha; norm_num [Kind.mult]; ring] at h

theorem cstar (hs : S.sig.kind = .Cstar) {η : ℝ} (hη : η < 4) :
    Nonempty (Estimate A.dg (radius A.toClassicalGroup) η M.matrix.integrand) := by
  have hθ : Admissible S A x (η + 0) :=
    below T.descent (by rw [hs]; norm_num [Kind.delta,Kind.mult]; exact hη)
  have h := selected T b M η hθ
  rwa [show A.sig.kind.alpha * η = η by
    rw [T.descent.dual,hs]; norm_num [Kind.dual,Kind.alpha,Kind.mult]] at h

end BMSZ.Theory.GoodAbsolute
