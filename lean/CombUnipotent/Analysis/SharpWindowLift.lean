import CombUnipotent.Analysis.SharpWindow

/-! # Ordinary convergence and failure of overconvergence for a full interval of source orders -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg
variable {S A U : ClassicalGroup} {l m : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  (P : DualPair S.native.defining A.native.defining B)
  (h : A.sig.kind = S.sig.kind.dual)

open QuotientDual Symplectic.Two ActualMargins
attribute [local instance] CompletedTensor.polynormable Two.model_poly
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  {s : ℝ} (Z : SphericalModel A s π J) (h₀ : 0 ≤ s) (h₁ : s ≤ 1)
  (hS : 0 < S.sig.rank) (hA : 0 < A.sig.rank)
  (d : Fock.OscillatorInput P) (cS : S.CoverData) (cA : A.CoverData)

variable {κ : ℕ} {τ : ℝ} (e : Split S.sig A.sig U.sig κ) (k : S.sig.kind = .Cstar)
  (hv : S.sig.p = S.sig.q)

def LiftInterval (B : Oscillator (S.G × A.G) l) (U : ClassicalGroup) (τ : ℝ)
    (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) : Prop :=
  ∃ p q c, ∃ I : MatrixIntegral A.dg (coefficients π J) (fun g ↦ B.coeff (1,g)) p q c,
    0 < c ∧ Projects B I π ∧
    QuotientDual.Paired ((Symplectic.target B).onQuotient I)
      ((Symplectic.target B).onRight I) (Pairing.reduce I.form) ∧
    IsGreatest {η | Bounded S.native.geometry S.sig.kind.mult η S.native.profile
      ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form)}
      (S.sig.kind.nu S.sig.dim + 1 - τ - U.sig.dim) ∧
    ¬ Bounded S.native.geometry S.sig.kind.mult (A.sig.dim - S.sig.kind.nu S.sig.dim)
      S.native.profile ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) ∧
    (Convergent S.native.geometry S.sig.kind.mult (S.sig.kind.nu S.sig.dim) U.sig.dim
      S.native.profile ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) ↔ τ < 1) ∧
    ¬ Convergent S.native.geometry S.sig.kind.mult (S.sig.kind.nu S.sig.dim + S.sig.kind.extra)
      U.sig.dim S.native.profile ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form)

include P Z h₀ h₁ hS hA d cS cA e k hv in
theorem interval (hs : order A s = -(κ:ℝ)-τ) (hτ : 0 ≤ τ) (ht : τ < 3) :
    Bounded A.native.geometry A.sig.kind.mult (-(κ:ℝ)-τ) A.native.profile π J ∧
    LiftInterval B U τ π J := by
  obtain ⟨hd,_,ho,hp⟩ := split_range e k hτ ht
  obtain ⟨p,q,c,I,hc,hi,hq,hg⟩ := spherical_greatest P e.src Z h₀ h₁ hS hA d cS cA (Or.inl hv)
    (hs.symm ▸ hd)
  have hB := Z.bounded h₁
  rw [hs] at hB hg
  have he := split_order e k (by linarith : -1 ≤ τ)
  refine ⟨hB,p,q,c,I,hc,hi,hq,he ▸ hg,fun hb ↦ hp.not_ge (hg.2 hb),?_,?_⟩
  · rw [he] at hg
    exact ⟨fun ⟨η,hη,hb⟩ ↦ by linarith [show η ≤ _ from hg.2 hb],
      fun h ↦ ⟨_,by linarith,hg.1⟩⟩
  · exact fun ⟨_,hl,hb⟩ ↦ ho (hl.trans_le (hg.2 hb))

end BMSZ.Analysis.Sharp
