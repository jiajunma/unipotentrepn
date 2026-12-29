import CombUnipotent.Analysis.NativeRallisBlockNative
import CombUnipotent.Analysis.NativeRallisBlockQuotient

/-! # Theorem 7.5 on the full range of Section 7.2 -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional.OnBlocks
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind}
  {Z : BlockRow AG UG RG s}
  {u : Z.Coordinates} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections RG}

open SiegelSeed QuotientDual Symplectic

namespace SiegelCharacter
variable {ν : ℝ}

variable {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {μ : ℝ} {κ : ℕ} {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)}
  {B : Pairing E H}

open StarExact

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
/-- The actual quotient of (7.14), for any choice of seminorm bounds
used to complete the matrix coefficient integral. -/
theorem Presentation.equiv {S : ScalarSection u ψ L} {T : ScalarSection u (reciprocal ψ) L'}
    {Y : Sections UG} (h : Presentation π B S T Y) {p q c}
    (I : MatrixIntegral AG.dg (coefficients π B)
      (Shift.coefficients (dk := RG.dk) S.compact T.compact L.τ Z.j) p q c) :
    ∃ e : StarExact.Star I.form ≃L[ℂ] Y.X, ∀ g z,
      e (I.form.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ E) (L.τ (Z.ι g)) z)) =
        Y.τ g (e (I.form.ker.mkQ z)) := by
  apply h.2.2.2.quotient_equiv I
  intro g x y
  rw [h.1]
  rfl

/-- Theorem 7.5, including the original embeddings, the two normalized
scalar models, (7.13), convergence and the topological intertwiner on
the quotient by the left kernel. The ambient signature determines the
constant in the strict inequality. -/
theorem theorem_7_5 (b : Block.System AG UG RG) (hr : Split RG.space)
    (hp : AG.sig.p ≤ UG.sig.p) (hq : AG.sig.q ≤ UG.sig.q)
    {d : AG.CoverData} (a : Contragredient d π σ B) (hπ : Genuine AG.native.defining π)
    (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B) :
    ∃ (Z : BlockRow AG UG RG AG.sig.kind.dual) (u : Z.Coordinates),
      Z.j = b.j ∧ Z.ι = b.ι ∧ Z.d.space = b.space ∧
      ∀ {ψ : u.frame.native.large →* ℂ} {ν : ℝ} (hψ : Continuous ψ)
        (hν : hasPower u ψ ν)
        (hz : RG.sig.kind = .M → ∀ t : u.frame.native.large,
          rep RG t.val = 1 → t ≠ 1 → ψ t = -1),
        2*|ν| - (UG.sig.p - AG.sig.p : ℕ) - RG.sig.kind.mult < μ →
        let c := of_plane hψ hν hz
        (∀ g, c.diagonal.val g ^ 2 = 1) ∧
        (∃ L L', Nonempty (ScalarSection u ψ L) ∧
          Nonempty (ScalarSection u (reciprocal ψ) L')) ∧
        ∀ {L} (S : ScalarSection u ψ L),
          ∃ Y, InducedCharts (c.diagonal.twist π) (c.diagonal.twist σ) u ψ Y ∧
            Z.IntegralData π B L Y ∧
            ∀ {L'} (T : ScalarSection u (reciprocal ψ) L'),
              Presentation π B S T Y ∧
              ∃ p q t, ∃ I : MatrixIntegral AG.dg (coefficients π B)
                (Shift.coefficients (dk := RG.dk) S.compact T.compact L.τ b.j) p q t,
                ∃ e : StarExact.Star I.form ≃L[ℂ] Y.X, ∀ g z,
                  e (I.form.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ E)
                    (L.τ (b.ι g)) z)) = Y.τ g (e (I.form.ker.mkQ z)) := by
  obtain ⟨Z,u,hj,hi,hs,hdim,_⟩ := BlockRow.doubling_chart b hr hp hq
  refine ⟨Z,u,hj,hi,hs,?_⟩
  intro ψ ν hψ hν hz hμ c
  obtain ⟨⟨L,⟨S⟩⟩,f⟩ := theorem_7_5_contragredient hψ hν hz a hπ hdim hb hμ
  obtain ⟨L',hL'⟩ := reciprocal_exists S hψ
  refine ⟨quadratic u ψ,⟨L,L',⟨S⟩,hL'⟩,?_⟩
  intro V X
  obtain ⟨Y,hY,hI,g⟩ := f X
  refine ⟨Y,hY,hI,?_⟩
  intro V' T
  obtain ⟨⟨p,q,t,⟨I⟩⟩,hP⟩ := g T
  refine ⟨hP,?_⟩
  rw [← hj,← hi]
  exact ⟨p,q,t,I,hP.equiv I⟩

end SiegelCharacter
end BMSZ.Theory.GoodIntegral.Directional.OnBlocks
