import CombUnipotent.Analysis.NativeRallisJetSmoothing

/-! # Iterated smoothing estimates in a family closed under first derivatives -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {π : G →* (E →L[ℂ] E)} {n : ℕ} {D : Fin n → E →L[ℂ] E}

/-- A seminorm and all its first derivatives are bounded by a single
member of the same family. The family can for example consist of
Hilbert seminorms, or seminorms controlled by compact derivatives. -/
def Next (D : Fin n → E →L[ℂ] E) (P : BMSZ.Howe.Scale.Controlled π → Prop) : Prop :=
  ∀ q, P q → ∃ p, P p ∧ q.p ≤ p.p ∧ ∀ x j, q.p (D j x) ≤ p.p x

variable {P : BMSZ.Howe.Scale.Controlled π → Prop}

theorem Next.moments (h : Next D P) (c : Coordinates G B n)
    (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ j, Generates π (c.d j) (D j))
    (q : BMSZ.Howe.Scale.Controlled π) (hq : P q) (k : ℕ) :
    ∃ (p : BMSZ.Howe.Scale.Controlled π) (C : ℝ), P p ∧ q.p ≤ p.p ∧ 0 < C ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, q.p (x -
        (InducedEstimate.target_smoothing c hs hd).approx k u x) ≤ C * u^k * p.p x := by
  have := BMSZ.Analysis.SectionTen.Moment.separating (X := E)
  let S := InducedEstimate.target_smoothing c hs hd
  have aux (k : ℕ) :
      ∃ (p : BMSZ.Howe.Scale.Controlled π) (C : ℝ), P p ∧ q.p ≤ p.p ∧ 0 < C ∧
        ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, q.p (S.residual u k x) ≤ C * u^k * p.p x := by
    induction k with
    | zero => exact ⟨q,1,hq,le_rfl,one_pos,.of_forall fun u x ↦ by simp [Smoothing.residual]⟩
    | succ k ih =>
      obtain ⟨p,C,hp,hl,hc,hC⟩ := ih
      obtain ⟨b,hb,hle,hD⟩ := h p hp
      obtain ⟨F,hf,hF⟩ := first_error c hs hd p
      refine ⟨b,C*F,hb,hl.trans hle,mul_pos hc hf,?_⟩
      filter_upwards [hC,hF 1 one_pos,self_mem_nhdsWithin] with u h₁ h₂ hu x
      have hu' : 0 < u := hu
      have he : p.p (x - S.A u x) ≤ F * u * b.p x := by
        simpa only [S,InducedEstimate.target_smoothing,mul_one] using h₂ (profile n 1 one_pos) x (b.p x) (apply_nonneg _ _) (hD x)
      exact (h₁ (x - S.A u x)).trans ((mul_le_mul_of_nonneg_left he
        (by positivity : 0 ≤ C * u^k)).trans_eq (by ring))
  simpa only [Smoothing.approx,sub_sub_cancel] using aux k

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
