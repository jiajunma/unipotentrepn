import CombUnipotent.Analysis.SymplecticDoubleProjection
import CombUnipotent.Analysis.SymplecticTwists

/-! # Strict tests with all unitary twists in the split configuration -/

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

def DualPair.equalFrames (D : DualPair X Y A) (h : S.copies = T.copies) :
    Oscillator.CartanFrames (CompactFrame.K l) A S.copies S.zeroWeights T.zeroWeights
      (t ∘ Prod.fst) (r ∘ Prod.snd) :=
  Symplectic.frames (CompactFrame.rotations l) D.basis X.data.rep Y.data.rep A D.implements
    _ _ X.data.factor (fun y ↦ by rw [h]; exact Y.data.factor y)

variable [ContinuousSMul ℂ E] {κ : ℕ} {U : Signature}

def strictExtra (s : Kind) (κ : ℕ) := -(κ:ℝ) - (if s = .B ∨ s = .Cstar then 0 else 1)

theorem DualPair.lemma_7_11 (D : DualPair X Y A) (h : Split S T U κ)
    (L : Formula T r dh)
    (hs : HC S.kind.alpha S.kind.beta (S.kind.nu S.dim) Ξ)
    (ht : HC T.kind.alpha T.kind.beta (T.kind.nu T.dim) Ξ')
    (hμ : -(κ:ℝ) - (if S.kind = .Cstar then 3 else 1) < μ)
    (d : RadialPolynomial.Geometry t α)
    (hπ : ∀ x, Continuous fun h ↦ π h x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) (χ : UnitaryCharacter H) :
    Convergent d' T.kind.mult (T.kind.nu T.dim) S.dim Ξ' (χ.twist π) J ∧
    ∃ (p : Seminorm ℂ (CompletedTensor E (Model l))) (q : Seminorm ℂ (CompletedTensor V (Model l)))
      (b : ℝ) (I : MatrixIntegral dh (coefficients (χ.twist π) J) (fun y ↦ A.coeff (1,y)) p q b),
      0 < b ∧ Projects A I (χ.twist π) ∧
      Bounded d S.kind.mult (corrected S T μ) Ξ ((target A).onQuotient I)
        (Pairing.reduce I.form) ∧
      (-(κ:ℝ)-1 < μ → Convergent d S.kind.mult (S.kind.nu S.dim) U.dim Ξ
        ((target A).onQuotient I) (Pairing.reduce I.form)) ∧
      (strictExtra S.kind κ < μ → Convergent d S.kind.mult (S.kind.nu S.dim + S.kind.extra)
        U.dim Ξ ((target A).onQuotient I) (Pairing.reduce I.form)) := by
  have hd := (h.lemma_7_11_first μ).mpr hμ
  have hb := (χ.bounded π J).mpr hf
  obtain ⟨p,q,b,I,hb',hp,_,he⟩ :=
    D.quotient h.src L hs ht hd d (χ.strong π hπ) hJ hb
  have hv : T.kind.nu T.dim - (S.dim:ℝ) < μ := by unfold first at hd; linarith
  exact ⟨⟨μ,hv,hb⟩,p,q,b,I,hb',hp,he,fun h' ↦ ⟨_,(h.lemma_7_11_second hd).1.mpr h',he⟩,
    fun h' ↦ ⟨_,(h.lemma_7_11_second hd).2.mpr h',he⟩⟩

end BMSZ.Analysis.Symplectic
