import CombUnipotent.Analysis.IntegralTenGroups

/-! # Corrected Proposition 6.12 with intrinsic Haar and spherical data -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
open Symplectic.Two ActualMargins
namespace ClassicalGroup

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  {O : Oscillator (R.G × S.G) n} {j : A.G →* R.G} {ι : U.G →* R.G}
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
variable {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))} {c : ℝ}
  (D : DualPair S.native.defining A.native.defining B)
  (hd : A.sig.kind = S.sig.kind.dual)
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)

include D hd hπ hb

theorem proposition_6_12 (hμ : 0 < first S.sig A.sig μ) :
    ∃ p q c, ∃ I : MatrixIntegral A.dg (coefficients π J) (fun g ↦ B.coeff (1,g)) p q c,
      0 < c ∧ Projects B I π ∧
      QuotientDual.Paired ((Symplectic.target B).onQuotient I)
        ((Symplectic.target B).onRight I) (Pairing.reduce I.form) ∧
      Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
        ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) := by
  have := A.right
  exact D.quotient hd (A.native.haar A.dg) S.native.hc A.native.hc hμ S.native.geometry
    hπ (pairing hb) hb

theorem specified (hμ : 0 < first S.sig A.sig μ) (I : MatrixIntegral A.dg (coefficients π J) (fun g ↦ B.coeff (1,g)) p q c) :
    Projects B I π ∧
      QuotientDual.Paired ((Symplectic.target B).onQuotient I)
        ((Symplectic.target B).onRight I) (Pairing.reduce I.form) ∧
      Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
        ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨_,_,_,L,_,_,_,hL⟩ := proposition_6_12 D hd hπ hb hμ
  have := A.right
  refine ⟨project_input B I,paired _ _,?_⟩
  rw [quotient_bound_iff _ _ _ S.native.hc.pos] at hL ⊢
  rwa [I.unique _ L.continuous_form L.formula] at hL

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
