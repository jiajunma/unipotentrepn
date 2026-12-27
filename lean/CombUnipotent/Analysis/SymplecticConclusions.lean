import CombUnipotent.Analysis.SymplecticSplitTests
import CombUnipotent.Analysis.SymplecticComparison

/-! # The corrected Proposition 7.4 on one system of completed tensor spaces -/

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

variable (Z : Averages dh dg π J B C S T U t r μ Ξ')

open Heisenberg.TensorIdentification

variable [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
  (X : Product l m ≃L[ℂ] Model n)
  {j : G →* L} {ι : Y →* L} (hsplit : Splits X O B C j ι)

variable (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t))

variable {α β γ : Type*} (d : RadialPolynomial.Geometry t α)
  (d' : RadialPolynomial.Geometry r β) (d₀ : RadialPolynomial.Geometry s γ)

def Averages.Tests (hsplit : Splits X O B C j ι)
    (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t)) (Ξ : Coord S.rank → ℝ)
    (Ξ₀ : Coord R.rank → ℝ) : Prop :=
    Convergent d' S.kind.mult (T.kind.nu T.dim) S.dim Ξ' π J ∧
    Convergent d S.kind.mult (S.kind.nu S.dim) U.dim Ξ
      ((target B).onQuotient (Z.I.source.step 1)) (Pairing.reduce (Z.I.source.form 1)) ∧
    Convergent d S.kind.mult (S.kind.nu S.dim) (T.dim + (U.dim : ℝ)) Ξ
      (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ) ∧
    ConvergentPair d' d₀ S.kind.mult U.dim Ξ' Ξ₀ π J
      (Z.I.ambient D hsplit.first (laws X O j)).left (Pairing.reduce (Z.I.target.form 1))

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]

def Averages.Matching (hsplit : Splits X O B C j ι)
    (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t)) : Prop :=
    (∀ x y, Z.Ω.form x y = Z.I.left.form (Z.I.fromLeft x) (Z.I.fromLeftDual y)) ∧
    (∀ x y, Z.Ω.form x y = Z.I.right.form (Z.I.fromRight x) (Z.I.fromRightDual y)) ∧
    ∃ φ : Z.I.LeftLift ≃L[ℂ] Z.I.RightLift,
      (∀ x, φ (Z.I.left.form.ker.mkQ (Z.I.fromLeft x)) =
        Z.I.right.form.ker.mkQ (Z.I.fromRight x)) ∧
      (∀ k x, φ ((target C).onQuotient Z.I.left k x) =
        (Z.I.reverseTarget (target C)).onQuotient Z.I.right k (φ x)) ∧
      ∀ k x, φ ((target C).onQuotient Z.I.left k (φ.symm (Z.I.right.form.ker.mkQ x))) =
        Z.I.right.form.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ E)
          ((Z.I.ambient D hsplit.first (laws X O j)).left (ι k)) x)

structure Conclusions (Z : Averages dh dg π J B C S T U t r μ Ξ')
    (hsplit : Splits X O B C j ι) (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t))
    (d : RadialPolynomial.Geometry t α) (d' : RadialPolynomial.Geometry r β)
    (d₀ : RadialPolynomial.Geometry s γ) (Ξ : Coord S.rank → ℝ)
    (Ξ₀ : Coord R.rank → ℝ) : Prop where
  tests : Z.Tests X d d' d₀ hsplit D Ξ Ξ₀
  bound : Bounded d S.kind.mult (corrected S T μ) Ξ
    ((target B).onQuotient (Z.I.source.step 1)) (Pairing.reduce (Z.I.source.form 1))
  first : Projects B (Z.I.source.step 1) π
  last : Projects C Z.I.left ((target B).onQuotient (Z.I.source.step 1))
  absolute : ∀ x y, Integrable (fun k ↦ Z.Ω.integrand k x y) (dh.prod dg)
  orders : ∀ x y,
    (∫ h, ∫ g, Z.Ω.integrand (h,g) x y ∂dg ∂dh) =
      ∫ g, ∫ h, Z.Ω.integrand (h,g) x y ∂dh ∂dg
  comparison : Z.Matching X hsplit D

theorem Averages.conclusions [SFinite dh] [SFinite dg]
    [MeasurableMul H] [MeasurableMul G] [dh.IsMulRightInvariant] [dg.IsMulRightInvariant]
    (h : Margins S T U μ) (a : ActualExtension.Ambient T U R)
    (M : Formula S t dh) (N : Formula T r dg)
    (hs : HC S.kind.alpha S.kind.beta (S.kind.nu S.dim) Ξ)
    (ht : HC T.kind.alpha T.kind.beta (T.kind.nu T.dim) Ξ')
    (hc : HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) Ξ₀) :
    Conclusions X Z hsplit D d d' d₀ Ξ Ξ₀ :=
  ⟨Z.four X hsplit D h a M N hs ht hc d d' d₀,Z.first_bound N h hs ht d,
    Z.first_projection,Z.second_projection,Z.Ω.absolute,
    fun x y ↦ (Z.Ω.orders x y).1.symm.trans (Z.Ω.orders x y).2,
    Z.comparison X hsplit D⟩

end Two
end BMSZ.Analysis.Symplectic
