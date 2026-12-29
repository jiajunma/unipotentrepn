import CombUnipotent.Analysis.NativeRallisCellComparison
import CombUnipotent.Analysis.NativeRallisBlockTheorem

/-! # The open orbit isomorphism and vanishing on both completed tensors -/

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

set_option maxHeartbeats 4400000 in
/-- Lemmas 7.6 and 7.7 in the same normalized realizations. The two
Schwartz spaces are chosen before the compact pictures. The integral
in (7.17) is taken through the actual zero extensions, and (7.18) is
tested on the full completed open tensor. -/
theorem lemmas_7_6_7 (b : Block.System AG UG RG) (hr : Split RG.space)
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
        (∃ L L', Nonempty (ScalarSection u ψ L) ∧
          Nonempty (ScalarSection u (reciprocal ψ) L')) ∧
        ∃ Y, InducedCharts (c.diagonal.twist π) (c.diagonal.twist σ) u ψ Y ∧
        ∃ (P P' : Sections UG) (v : P.X → UG.G → ℂ) (v' : P'.X → UG.G → ℂ),
          SchwartzSeries u (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) P v ∧
          SchwartzSeries u (targetScalar fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹)
            P' v' ∧
          ∀ {L L'} (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L'),
            ∃ (a : P.X →L[ℂ] L.X) (b : P'.X →L[ℂ] L'.X),
              Function.Injective a ∧ Function.Injective b ∧
              (∀ x z, (scalarValues S).value (a x) z =
                Extension.extendsByZero Z.ι (u.frame.native.char ψ) (v x) z) ∧
              (∀ y z, (scalarValues T).value (b y) z =
                Extension.extendsByZero Z.ι (u.frame.native.char (reciprocal ψ)) (v' y) z) ∧
              (∀ h x, a (P.τ h x) = L.τ (Z.ι h) (a x)) ∧
              (∀ h y, b (P'.τ h y) = L'.τ (Z.ι h) (b y)) ∧
              ∃ p q t, ∃ I : MatrixIntegral AG.dg (coefficients π B)
                (OpenCell.Compact.pull a b (Shift.coefficients (dk := RG.dk) S.compact T.compact L.τ Z.j)) p q t,
                (∃ e : StarExact.Star I.form ≃L[ℂ] Y.X, ∀ g z,
                  e (I.form.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ E) (P.τ g) z)) =
                    Y.τ g (e (I.form.ker.mkQ z))) ∧
                ∀ {p' q' t'} (J : MatrixIntegral AG.dg (coefficients π B)
                  (Shift.coefficients (dk := RG.dk) S.compact T.compact L.τ Z.j) p' q' t'),
                  (∀ z, (∀ w, J.form z (CompletedTensor.map (ContinuousLinearMap.id ℂ H) b w) = 0) →
                    ∀ w, J.form z w = 0) ∧
                  (∀ w, (∀ z, J.form (CompletedTensor.map (ContinuousLinearMap.id ℂ E) a z) w = 0) →
                    ∀ z, J.form z w = 0) := by
  obtain ⟨Z,u,hj,hi,hs,hdim,_⟩ := BlockRow.doubling_chart b hr hp hq
  refine ⟨Z,u,hj,hi,hs,?_⟩
  intro ψ ν hψ hν hz hμ c
  obtain ⟨X,⟨S⟩⟩ := normalized_exists u ψ hψ
  obtain ⟨X',hX'⟩ := reciprocal_exists S hψ
  obtain ⟨r⟩ := RallisRange.SourceNorms.smooth_pair a hπ
  obtain ⟨Y,hY⟩ := target_exists_for (c.diagonal.twist π) (c.diagonal.twist σ) c
  refine ⟨⟨X,X',⟨S⟩,hX'⟩,Y,hY,?_⟩
  rw [Z.d.signature.mult] at hμ
  cases hY with
  | charts Q Q' hpr hσ hπ =>
    obtain ⟨P,P',v,v',h,h',forms⟩ :=
      c.compact_compare r (on_plane u).1 hdim hb hμ Q Q' hpr hσ hπ
    refine ⟨P,P',v,v',h,h',?_⟩
    intro L L' S T
    obtain ⟨l,l',i,i',e,e',t,t',p,q,k,I,he,ht⟩ := forms S T
    exact ⟨l,l',i,i',e,e',t,t',p,q,k,I,he,fun J ↦ ⟨(ht J).left,(ht J).right⟩⟩

end SiegelCharacter
end BMSZ.Theory.GoodIntegral.Directional.OnBlocks
