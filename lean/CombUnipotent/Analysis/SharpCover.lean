import CombUnipotent.Analysis.SharpTrivial

/-! # The single lift with equal multiplicities, including pullback to a cover -/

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

open QuotientDual ActualMargins
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

include P in
theorem cover_quotient (he : A.sig.kind.mult = S.sig.kind.mult)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hd : 0 < first S.sig A.sig μ) :
    ∃ p q c, ∃ I : MatrixIntegral A.dg (coefficients π J) (fun g ↦ B.coeff (1,g)) p q c,
      0 < c ∧ Projects B I π ∧
      QuotientDual.Paired ((Symplectic.target B).onQuotient I)
        ((Symplectic.target B).onRight I) (Pairing.reduce I.form) ∧
      Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
        ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) := by
  have := A.right
  have hm : S.sig.copies = A.sig.copies := by
    exact_mod_cast (show (S.sig.copies:ℝ) = A.sig.copies by
      rw [S.sig.copies_eq,A.sig.copies_eq,he])
  have hx := (P.equalFrames hm).chart
  rw [weights_dim S.sig,hm,weights_dim A.sig,A.sig.copies_eq,he] at hx
  have hJ := ClassicalGroup.pairing hb
  obtain ⟨f,p,q,hf,hb,hp,hq,hc⟩ := hb
  have Q : Controlled (coefficients π J) f :=
    ⟨p,q,hp,hq,fun x ↦ (hf x).le,hc,
      fun x u ↦ (hJ.comp ((hπ x).prodMk continuous_const)).measurable⟩
  let L := A.native.haar A.dg
  have H := A.native.hc
  have D := A.sig.restrictedDensity L.subset L.pos
  unfold Kind.alpha Kind.beta at H D
  rw [he] at H D hb
  have hpos : 0 < S.sig.kind.mult := by
    have hp := S.sig.kind.alpha_pos
    unfold Kind.alpha at hp
    linarith
  have hd' : A.sig.kind.nu A.sig.dim - S.sig.dim < μ := by
    unfold first at hd
    linarith
  obtain ⟨p,q,c,I,hc,hI⟩ := OscillatorChart.first_lift_paper hpos H D S.native.hc L.cartan hd'
    (d := A.native.geometry) hb Q B.move hx S.native.defining.data.identity
    (fun y v ↦ ((B.coeff_continuous y v).comp (continuous_const.prodMk continuous_id)).measurable)
  exact ⟨p,q,c,I,hc,project_input B I,paired _ _,
    (quotient_bound_iff (Symplectic.target B) I S.native.geometry S.native.hc.pos).mpr hI⟩

end BMSZ.Analysis.Sharp
