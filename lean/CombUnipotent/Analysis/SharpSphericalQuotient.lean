import CombUnipotent.Analysis.SharpPrincipalModel

/-! # Spherical sources attaining the loss on the actual lift -/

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

include P h Z h₀ h₁ hS hA d cS cA

theorem spherical_greatest (hv : S.sig.p = S.sig.q ∨ ¬ unitaryGrade A.sig.kind)
    (hd : 0 < first S.sig A.sig (order A s)) :
    ∃ p q c, ∃ I : MatrixIntegral A.dg (coefficients π J) (fun g ↦ B.coeff (1,g)) p q c,
      0 < c ∧ Projects B I π ∧
      QuotientDual.Paired ((Symplectic.target B).onQuotient I)
        ((Symplectic.target B).onRight I) (Pairing.reduce I.form) ∧
      IsGreatest {η | Bounded S.native.geometry S.sig.kind.mult η S.native.profile
        ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form)}
        (corrected S.sig A.sig (order A s)) := by
  obtain ⟨p,q,c,I,hc,hp,hq,_⟩ :=
    ClassicalGroup.proposition_6_12 P h Z.cont (Z.bounded h₁) hd
  obtain ⟨x,y,hxy,he⟩ := Z.witness h₀
  have ha := aligned P cS cA (d.normalized cS.standard cA.standard (Or.inl h)) (inactive hv) he
  exact ⟨p,q,c,I,hc,hp,hq,greatest P h I Z.cont (Z.bounded h₁) hd hS hA x y hxy ha⟩

end BMSZ.Analysis.Sharp
