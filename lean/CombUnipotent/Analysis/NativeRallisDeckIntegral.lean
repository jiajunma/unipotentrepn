import CombUnipotent.Analysis.NativeRallisDeckFull
import CombUnipotent.Analysis.NativeRallisDeckRadicals
import CombUnipotent.Analysis.NativeRallisDeckSource

/-! # The two radical quotients in the first ordinary integral -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Analysis.Positive Symplectic Heisenberg Symplectic.Two
open Moment.Cycle.Stabilizer.SquareRoot
open MeasureTheory
open scoped Classical

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {A S : ClassicalGroup} (P : SchrödingerPair S A)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] (π : A.G →* (E →L[ℂ] E))
  (γ : UnitaryCharacter A.G)
  {H : Type} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [PolynormableSpace ℂ H] (σ : A.G →* (H →L[ℂ] H)) (B : Pairing E H)
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor H (Model P.dim))}
  {p' : Seminorm ℂ (CompletedTensor (space π) (Model P.dim))}
  {q' : Seminorm ℂ (CompletedTensor (space σ) (Model P.dim))} {m n : ℝ}
  (I : MatrixIntegral A.dg (coefficients (γ.twist π) B) (fun a ↦ P.ω.coeff (1,a)) p q m)
  (J : MatrixIntegral A.dg (coefficients (γ.twist (action P.source π)) (pair π σ B))
    (fun a ↦ P.ω.coeff (1,a)) p' q' n)

omit [IsTopologicalAddGroup H] [PolynormableSpace ℂ H] in
theorem integral_projection (hγ : TrivialOnKernel γ) (x : E) (u : Model P.dim) :
    I.form.ker.mkQ (pureTensor (projection π x) u) = I.form.ker.mkQ (pureTensor x u) := by
  have := A.right
  obtain ⟨f,_,_,hf,_⟩ := Symplectic.project_input P.ω (π := γ.twist π) (J := B) I
  rw [← hf,← hf]
  exact congrArg f (full_projection P π γ hγ x u)

theorem projected_coefficient (d : A.CoverData) (b : QuotientDual.Paired π σ B)
    (a : A.G) (x : E) (y : H) :
    B (γ.twist π a (projection π x)) y =
      pair π σ B (γ.twist (action d π) a (project π x)) (project σ y) := by
  rw [← twist_project π γ d,pair_project d b,← adjoint d b]
  change B (γ.val a • π a (projection π x)) y = B (projection π (γ.val a • π a x)) y
  rw [map_smul (projection π), equivariant d]

theorem first_equiv (hγ : TrivialOnKernel γ) (b : QuotientDual.Paired π σ B) :
    Nonempty (LiftEquiv (Symplectic.target P.ω) I J (project π) (project σ)) := by
  apply radical_equiv _ _ _ _ _ (inc π) (inc σ) (retract P.source π) (retract P.source σ)
  intro x u y v
  have he := integral_projection P π γ B I hγ x u
  rw [← Pairing.reduce_mk,← he,Pairing.reduce_mk,I.formula,J.formula]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun a ↦
    congrArg (fun t : ℂ ↦ t * P.ω.coeff (1,a) u v)
      (projected_coefficient π γ σ B P.source b a x y)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
