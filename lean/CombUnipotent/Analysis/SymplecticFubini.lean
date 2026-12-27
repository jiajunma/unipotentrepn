import CombUnipotent.Analysis.SymplecticIterations
import CombUnipotent.Analysis.QuotientDualGrowth

/-! # Fubini and the equivariant comparison on the two actual quotients -/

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

theorem Averages.agreement [SFinite dh] [SFinite dg] :
    (∀ x y, Z.Ω.form x y = Z.I.left.form (Z.I.fromLeft x) (Z.I.fromLeftDual y)) ∧
    (∀ x y, Z.Ω.form x y = Z.I.right.form (Z.I.fromRight x) (Z.I.fromRightDual y)) ∧
    ∃ φ : Z.I.LeftLift ≃L[ℂ] Z.I.RightLift,
      (∀ x, φ (Z.I.left.form.ker.mkQ (Z.I.fromLeft x)) =
        Z.I.right.form.ker.mkQ (Z.I.fromRight x)) ∧
      (∀ k x, φ ((target C).onQuotient Z.I.left k x) =
        (Z.I.reverseTarget (target C)).onQuotient Z.I.right k (φ x)) ∧
      ∀ k y, φ.symm ((Z.I.reverseTarget (target C)).onQuotient Z.I.right k y) =
        (target C).onQuotient Z.I.left k (φ.symm y) :=
  ⟨Z.I.fromLeft_pair Z.Ω,Z.I.fromRight_pair Z.Ω,Z.I.proposition_7_4_target (target C) Z.Ω⟩

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem Averages.input (N : Formula T r dg) (h : Margins S T U μ)
    (ht : HC T.kind.alpha T.kind.beta (T.kind.nu T.dim) Ξ') :
    Nonempty (Input S.kind.mult S.kind.beta (T.kind.nu T.dim) μ Ξ'
      (T.restricted N.region N.b) Z.w) := by
  have hw := Z.bound
  rw [← h.mult] at hw
  have hb : T.kind.beta = S.kind.beta := by unfold Kind.beta; rw [h.mult]
  rw [← hb,← h.mult]
  exact ⟨T.input N.subset N.pos ht (fun y ↦ (Z.pos y).le) hw⟩

end Two
end BMSZ.Analysis.Symplectic
