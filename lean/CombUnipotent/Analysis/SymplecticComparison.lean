import CombUnipotent.Analysis.SymplecticConvergence

/-! # The two restrictions and the four assertions of Proposition 7.4 together -/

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

variable (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t))

theorem Averages.comparison [SFinite dh] [SFinite dg] :
    (∀ x y, Z.Ω.form x y = Z.I.left.form (Z.I.fromLeft x) (Z.I.fromLeftDual y)) ∧
    (∀ x y, Z.Ω.form x y = Z.I.right.form (Z.I.fromRight x) (Z.I.fromRightDual y)) ∧
    ∃ φ : Z.I.LeftLift ≃L[ℂ] Z.I.RightLift,
      (∀ x, φ (Z.I.left.form.ker.mkQ (Z.I.fromLeft x)) =
        Z.I.right.form.ker.mkQ (Z.I.fromRight x)) ∧
      (∀ k x, φ ((target C).onQuotient Z.I.left k x) =
        (Z.I.reverseTarget (target C)).onQuotient Z.I.right k (φ x)) ∧
      ∀ k x, φ ((target C).onQuotient Z.I.left k (φ.symm (Z.I.right.form.ker.mkQ x))) =
        Z.I.right.form.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ E)
          ((Z.I.ambient D hsplit.first (laws X O j)).left (ι k)) x) := by
  obtain ⟨hl,hr,φ,hφ,ha,_⟩ := Z.agreement
  exact ⟨hl,hr,φ,hφ,ha,Z.I.intertwines_ambient ι (target C) D hsplit.first
    (laws X O j) hsplit.second hφ⟩

end Two
end BMSZ.Analysis.Symplectic
