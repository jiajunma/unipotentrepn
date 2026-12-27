import CombUnipotent.Analysis.SymplecticProjection
import CombUnipotent.Analysis.SymplecticMargins

/-! # The general integral quotient and both strict tests for a single lift -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

variable {l : ℕ} {G H : Type*} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]
  {S T : Signature} {t : G → Coord S.rank} {r : H → Coord T.rank}
  {X : Defining S t} {Y : Defining T r} {A : Oscillator (G × H) l}
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
  {π : H →* (E →L[ℂ] E)} {J : Pairing E V}
  [MeasurableSpace H] [OpensMeasurableSpace H] [MeasurableMul H] {dh : Measure H}
  [dh.IsMulRightInvariant] {α β : Type*}
  {d : RadialPolynomial.Geometry t α} {d' : RadialPolynomial.Geometry r β}

open ActualMargins

theorem DualPair.quotient (D : DualPair X Y A) (h : T.kind = S.kind.dual)
    (L : Formula T r dh)
    (hs : HC S.kind.alpha S.kind.beta (S.kind.nu S.dim) Ξ)
    (ht : HC T.kind.alpha T.kind.beta (T.kind.nu T.dim) Ξ')
    (hm : 0 < first S T μ)
    (d : RadialPolynomial.Geometry t α)
    (hπ : ∀ x, Continuous fun h ↦ π h x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) :
    ∃ (p : Seminorm ℂ (CompletedTensor E (Model l))) (q : Seminorm ℂ (CompletedTensor V (Model l)))
      (b : ℝ) (I : MatrixIntegral dh (coefficients π J) (fun y ↦ A.coeff (1,y)) p q b),
      0 < b ∧ Projects A I π ∧
      QuotientDual.Paired ((target A).onQuotient I) ((target A).onRight I) (Pairing.reduce I.form) ∧
      Bounded d S.kind.mult (corrected S T μ) Ξ ((target A).onQuotient I)
        (Pairing.reduce I.form) := by
  obtain ⟨p,q,b,I,hb,hw,_⟩ := Symplectic.quotient X.data Y.data A h D.implements
    (CompactFrame.cover D.basis rfl) π J L hs ht hm d d' hπ hJ hf
  exact ⟨p,q,b,I,hb,project_input A I,paired _ _,hw⟩

theorem second_iff (S T U : Signature) (μ ε : ℝ) :
    S.kind.nu S.dim + ε - U.dim < corrected S T μ ↔
      ε < second S T U ∧ S.kind.delta + ε < first S T μ + second S T U := by
  simp only [corrected,second,loss]
  rcases le_total (S.kind.delta - first S T μ) 0 with h|h
  · rw [max_eq_right h]
    constructor <;> intro ha
    · exact ⟨by linarith,by linarith⟩
    · linarith [ha.1]
  · rw [max_eq_left h]
    constructor <;> intro ha
    · exact ⟨by linarith,by linarith⟩
    · linarith [ha.2]

omit [Group G] [TopologicalSpace G] in
theorem next_convergent {U : Signature} {Y V : Type*} [AddCommGroup Y] [Module ℂ Y]
    [TopologicalSpace Y] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {π : G → Y →L[ℂ] Y} {J : Pairing Y V}
    (hb : Bounded d S.kind.mult (corrected S T μ) Ξ π J) {ε : ℝ}
    (h₁ : ε < second S T U) (h₂ : S.kind.delta + ε < first S T μ + second S T U) :
    Convergent d S.kind.mult (S.kind.nu S.dim + ε) U.dim Ξ π J :=
  ⟨_,(second_iff S T U μ ε).mpr ⟨h₁,h₂⟩,hb⟩

end BMSZ.Analysis.Symplectic
