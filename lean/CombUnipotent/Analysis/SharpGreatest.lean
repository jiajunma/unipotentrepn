import CombUnipotent.Analysis.SharpQuotient
import CombUnipotent.Analysis.SharpClassification

/-! # Attainment and optimality of the corrected bound on the integral lift -/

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

open QuotientDual
attribute [local instance] CompletedTensor.polynormable Two.model_poly
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))} {c μ η : ℝ}
  [IsTopologicalAddGroup V] {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  (I : MatrixIntegral A.dg (coefficients π J) (fun g ↦ B.coeff (1,g)) p q c)
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
  (hD : 0 < ActualMargins.first S.sig A.sig μ) (hS : 0 < S.sig.rank) (hT : 0 < A.sig.rank)
  (x : E) (y : V) (ha : Attains A μ (fun g ↦ J (π g x) y))
  (hp : Aligned B (fun g ↦ J (π g x) y))

include P h hπ hb hD hS hT ha hp

theorem greatest :
    IsGreatest {η | Bounded S.native.geometry S.sig.kind.mult η S.native.profile
      ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form)}
      (Symplectic.corrected S.sig A.sig μ) := by
  refine ⟨(ClassicalGroup.specified P h hπ hb hD I).2.2,fun η hη ↦ ?_⟩
  have hc : Continuous fun g ↦ J (π g x) y :=
    (ClassicalGroup.pairing hb).comp ((hπ x).prodMk continuous_const)
  exact quotient_optimal P h I x y hS hT ha hc.measurable hp hη

theorem next_iff (ν W : ℝ) :
    Convergent S.native.geometry S.sig.kind.mult ν W S.native.profile
      ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) ↔
    ν - W < Symplectic.corrected S.sig A.sig μ := by
  have he := greatest P h I hπ hb hD hS hT x y ha hp
  exact ⟨fun ⟨_,hr,hu⟩ ↦ hr.trans_le (he.2 hu),fun hr ↦ ⟨_,hr,he.1⟩⟩

theorem lemma_7_11_iff {κ : ℕ} (e : ActualMargins.Split S.sig A.sig U.sig κ) :
    (Convergent S.native.geometry S.sig.kind.mult (S.sig.kind.nu S.sig.dim) U.sig.dim
      S.native.profile ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) ↔
      -(κ:ℝ)-1 < μ) ∧
    (Convergent S.native.geometry S.sig.kind.mult (S.sig.kind.nu S.sig.dim + S.sig.kind.extra)
      U.sig.dim S.native.profile ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) ↔
      -(κ:ℝ) - (if S.sig.kind = .B ∨ S.sig.kind = .Cstar then 0 else 1) < μ) := by
  rw [next_iff P h I hπ hb hD hS hT x y ha hp,next_iff P h I hπ hb hD hS hT x y ha hp]
  exact e.lemma_7_11_second hD

end BMSZ.Analysis.Sharp
