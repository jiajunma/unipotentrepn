import CombUnipotent.Theory.GoodAbsoluteRows

/-! # Ordinary and residual oscillator radii -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

variable {S A : Stage} {x : ℕ} {B : ClassicalGroup} {e θ : ℝ}
    (d : Successor S A x) (he : e = 0 ∨ S.sig.kind = .Cstar ∧ e = 2)
    (hn : (B.sig.dim : ℝ) + e = S.sig.dim)

include d he hn in
theorem shifted_strict : 0 < first B.sig A.sig A.order := by
  rcases he with rfl|⟨hc,rfl⟩
  · have h := strict d
    unfold first at *
    linarith
  cases ha : A.rows with
  | nil =>
    have hs := A.dimension
    rw [ha,d.dual,hc] at hs
    rw [first,Stage.order,ha,d.dual,hc]
    norm_num [Kind.dual,Kind.shift,Kind.nu] at hs ⊢
    rw [hs,Nat.cast_zero]
    linarith [Nat.cast_nonneg (α := ℝ) B.sig.dim]
  | cons y ys =>
    have h := margin d ha
    have hl := below (θ := 2) d (by rw [hc]; norm_num [Kind.delta,Kind.mult]) y ys ha
    unfold first at *
    linarith

/-- All admissible moments on a fixed completed tensor pair.
The residual family has two fewer dimensions in its middle group. -/
def Moments (S A : Stage) (x : ℕ) (e : ℝ) {E V : Type}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (K : A.G → Pairing E V) : Prop :=
  ∀ θ, Admissible S A x (θ + e) →
    Nonempty (Estimate A.dg (radius A.toClassicalGroup) (A.sig.kind.alpha * θ) K)

variable {l : ℕ} {Ω : Oscillator (B.G × A.G) l}
    {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
    (D : DualPair B.native.defining A.native.defining Ω)
    (hd : A.sig.kind = B.sig.kind.dual) (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult A.order A.native.profile π J)

variable {p : Seminorm ℂ (CompletedTensor E (Model l))}
    {q : Seminorm ℂ (CompletedTensor V (Model l))} {c : ℝ}
    (I : MatrixIntegral A.dg (coefficients π J) (fun g ↦ Ω.coeff (1,g)) p q c)

include d he hn D hd hπ hb

theorem moments : Moments S A x e I.integrand := by
  intro θ hθ
  cases h : A.rows with
  | nil =>
    obtain ⟨H⟩ := specified D hd hπ hb I (shifted_strict d he hn)
    have hz := zero (last d h).1
    exact ⟨{ H with
      integrable := fun x y ↦ by simpa only [hz,mul_zero] using H.integrable x y
      bound := fun x y ↦ by simpa only [hz,mul_zero] using H.bound x y }⟩
  | cons y ys =>
    refine specified D hd hπ hb I ?_
    have hm := margin d h
    unfold first at *
    linarith [hθ y ys h]

theorem row : ∃ p q c, ∃ M : MatrixIntegral A.dg (coefficients π J)
    (fun g ↦ Ω.coeff (1,g)) p q c, 0 < c ∧ Moments S A x e M.integrand := by
  obtain ⟨p,q,c,M,hc,_⟩ :=
    ClassicalGroup.proposition_6_12 D hd hπ hb (shifted_strict d he hn)
  exact ⟨p,q,c,M,hc,moments d he hn D hd hπ hb M⟩

end BMSZ.Theory.GoodAbsolute
