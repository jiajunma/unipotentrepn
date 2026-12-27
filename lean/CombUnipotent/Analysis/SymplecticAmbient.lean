import CombUnipotent.Analysis.SymplecticFubini
import CombUnipotent.Analysis.ActualExtensionRestriction

/-! # The ambient signature and the two embeddings in (7.7) -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity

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
  [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
  {π : G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Two

attribute [local instance] model_poly CompletedTensor.polynormable

variable (Z : Averages dh dg π J B C S T U t r μ Ξ')

open Heisenberg.TensorIdentification

variable [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
  (X : Product l m ≃L[ℂ] Model n)
  {j : G →* L} {ι : Y →* L} (hsplit : Splits X O B C j ι)

theorem ambient_copies (h : Margins S T U μ) (a : ActualExtension.Ambient T U R) :
    R.copies = S.copies := by
  have he : (R.copies : ℝ) = (S.copies : ℝ) := by
    rw [R.copies_eq,S.copies_eq,a.mult,h.mult]
  exact_mod_cast he

theorem ambient_HC (h : Margins S T U μ) (a : ActualExtension.Ambient T U R)
    (hc : HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) Ξ₀) :
    Nonempty (HC S.kind.alpha S.kind.beta (T.kind.nu T.dim + U.dim) Ξ₀) := by
  unfold Kind.alpha Kind.beta at hc
  rw [a.nu,a.mult,h.mult] at hc
  exact ⟨hc⟩

def ambientRate (S T U : Signature) {R : Signature} (s : L → Coord R.rank)
    (t : H → Coord S.rank) (a : L × H) :=
  exp (Analysis.joint S.kind.alpha S.kind.beta (T.dim + (U.dim:ℝ)) S.dim (s a.1) (t a.2))

variable (h : Margins S T U μ) (a : ActualExtension.Ambient T U R)

include h a in
theorem ambient_control [CompactSpace K₀] [BorelSpace L] [BorelSpace H]
    [SecondCountableTopology L]
    (P : Oscillator.CartanFrames K₀ O R.copies R.zeroWeights S.zeroWeights
      (s ∘ Prod.fst) (t ∘ Prod.snd)) :
    Nonempty (Controlled (coeff X O) (ambientRate S T U (R := R) s t)) := by
  have he : (R.dim : ℝ) = (T.dim : ℝ) + U.dim := by rw [a.dim,Nat.cast_add]
  have hc := doubledChart (T := T) (U := U) (ambient_copies h a) he X P
  exact hc.controlled (fun x v ↦ (TensorIdentification.continuous X O x v).measurable)

end Two
end BMSZ.Analysis.Symplectic
