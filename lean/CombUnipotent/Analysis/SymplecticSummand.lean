import CombUnipotent.Analysis.SymplecticReverse

/-! # The two rows of Lemma 7.9 with one common input threshold -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  {K K' K₀ : Type*} [TopologicalSpace K] [TopologicalSpace K'] [TopologicalSpace K₀]
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
open Real (exp)
open QuotientDual ActualMargins

variable [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
  {π : G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Two

attribute [local instance] model_poly CompletedTensor.polynormable

open Heisenberg.TensorIdentification

variable [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
  {j : G →* L} {ι : Y →* L}

variable {α β γ : Type*} (d : RadialPolynomial.Geometry t α)
  (d' : RadialPolynomial.Geometry r β) (d₀ : RadialPolynomial.Geometry s γ)

variable {F : Realization B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀}
  (N : Normalization F j ι)


variable {k κ : ℕ}

/-- The rows of Lemma 7.9 at the original size k and at the smaller size k−2. -/
def Appears (S T U : Signature) (k κ : ℕ) : Prop :=
  (Split S T U κ ∧ S.dim = k) ∨ (∃ A, Split A T U κ ∧ A.kind = .Cstar ∧
    S.kind = .Cstar ∧ S.dim + 2 = A.dim ∧ A.dim = k)

namespace Appears
variable (h : Appears S T U k κ)

include h
theorem member : Positive.Member S.kind k S.dim := by
  rcases h with h | ⟨A,_,_,hs,he,rfl⟩
  · exact .inl h.2
  · exact .inr ⟨hs,he⟩

theorem ambient (e : ActualExtension.Ambient T U R) :
    (R.dim:ℝ) = S.kind.doubled k ∧ R.p = R.q := by
  rw [e.dim,Nat.cast_add,e.left,e.right]
  rcases h with ⟨h,rfl⟩ | ⟨A,h,ha,hs,_,rfl⟩
  · rw [h.left,h.right]
    exact ⟨h.total,by omega⟩
  · rw [hs,← ha,h.left,h.right]
    exact ⟨h.total,by omega⟩

theorem margins (hμ : -(κ:ℝ)-1 < μ) :
    Margins S T U μ ∧
    (S.dim = k → (S.kind.nu S.dim + S.kind.extra - U.dim < corrected S T μ ↔
      -(κ:ℝ) - (if S.kind = .B ∨ S.kind = .Cstar then 0 else 1) < μ)) ∧
    (S.dim + 2 = k → S.kind.nu S.dim + S.kind.extra - U.dim < corrected S T μ) := by
  rcases h with ⟨h,rfl⟩ | ⟨A,h,ha,hs,he,rfl⟩
  · have hm := Margins.of_split h hμ
    exact ⟨hm,fun _ ↦ (h.lemma_7_11_second hm.initial).2,by omega⟩
  · obtain ⟨hm,hb⟩ := Margins.smaller h hμ ha hs he
    exact ⟨hm,by omega,fun _ ↦ hb⟩

theorem over_test (hμ : -(κ:ℝ)-1 < μ)
    (hb : S.dim + 2 = k ∨
      -(κ:ℝ) - (if S.kind = .B ∨ S.kind = .Cstar then 0 else 1) < μ) :
    S.kind.nu S.dim + S.kind.extra - U.dim < corrected S T μ := by
  rcases h.member with he|he
  · apply ((h.margins hμ).2.1 he).mpr
    exact hb.resolve_left (by omega)
  · exact (h.margins hμ).2.2 he.2

end Appears

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [BorelSpace G] [BorelSpace H] [BorelSpace L]
  [SecondCountableTopology G] [SecondCountableTopology L]
  [SFinite dh] [SFinite dg] [MeasurableMul H] [MeasurableMul G]
  [dh.IsMulRightInvariant] [dg.IsMulRightInvariant]

variable [ContinuousSMul ℂ E]

include N in
/-- In particular no overconvergence of the second lift is needed to
identify the two orders in any summand of Theorem 7.12. -/
theorem Normalization.summand (h : Appears S T U k κ) (hμ : -(κ:ℝ)-1 < μ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) (χ : UnitaryCharacter G)
    (hn : dh ≠ 0) (hi : Positive.Irreducible (trivialFull O)) :
    ∃ (X : Product l m ≃L[ℂ] Model n) (hX : Splits X O B C j ι)
        (Z : Averages dh dg (χ.twist π) J B C S T U t r μ Ξ')
        (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t)),
      Conclusions X Z hX D d d' d₀ Ξ Ξ₀ ∧ Identified X Z hX D d Ξ ∧
      (S.dim + 2 = k ∨ -(κ:ℝ) - (if S.kind = .B ∨ S.kind = .Cstar then 0 else 1) < μ →
        Convergent d S.kind.mult (S.kind.nu S.dim + S.kind.extra) U.dim Ξ
        ((target B).onQuotient (Z.I.source.step 1)) (Pairing.reduce (Z.I.source.form 1))) := by
  obtain ⟨X,hX,Z,D,H⟩ := N.proposition_7_4 d d' d₀ (h.margins hμ).1 (χ.strong π hπ) hJ
    ((χ.bounded π J).mpr hf)
  obtain ⟨hr,hb⟩ := h.ambient F.ambient
  exact ⟨X,hX,Z,D,H,lemma_7_10 X hX d N Z D h.member hr hb hn hi,
    fun h' ↦ ⟨_,h.over_test hμ h',H.bound⟩⟩


end Two
end BMSZ.Analysis.Symplectic
