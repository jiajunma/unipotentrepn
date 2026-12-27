import CombUnipotent.Analysis.DoubleRadical

/-! # The canonical isomorphism of the two lifts -/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
variable {J Z : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace J] [TopologicalSpace Z]
  {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}
  {a : G → ℝ} {b : H × G → ℝ} {d : H → ℝ}
  {P : Controlled A a} {Q : Controlled B b} {D : Controlled C d}
  {e : H} {i : G} {M : Move B e} {N : Move (B ∘ Prod.swap) i}

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] [IsTopologicalAddGroup J]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F] [PolynormableSpace ℂ J]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology J]

namespace Iterations
variable (I : Iterations dh dg P Q D M N)

theorem open_left : IsOpenMap I.fromLeft ∧ Function.Surjective I.fromLeft := by
  have : FirstCountableTopology (CompletedTensor E F) := CompletedTensor.first_countable
  have : PolynormableSpace ℂ (CompletedTensor E F) := CompletedTensor.polynormable
  exact CompletedTensor.map_open_surjective (I.source.proj e) (ContinuousLinearMap.id ℂ J)
    (I.source.form e).ker.mkQ_surjective Function.surjective_id (I.source.form e).ker.isOpenMap_mkQ
    (Homeomorph.refl _).isOpenMap

theorem open_right : IsOpenMap I.fromRight ∧ Function.Surjective I.fromRight := by
  have : FirstCountableTopology (CompletedTensor F J) := CompletedTensor.first_countable
  have : PolynormableSpace ℂ (CompletedTensor F J) := CompletedTensor.polynormable
  obtain ⟨ho,hs⟩ :=
    CompletedTensor.map_open_surjective (ContinuousLinearMap.id ℂ E) (I.target.proj i)
      Function.surjective_id (I.target.form i).ker.mkQ_surjective (Homeomorph.refl _).isOpenMap
      (I.target.form i).ker.isOpenMap_mkQ
  exact ⟨ho.comp CompletedTensor.assoc.isOpenMap,
    hs.comp CompletedTensor.assoc.surjective⟩

variable [SFinite dh] [SFinite dg]

/-- Construct both iterated integrals, their common pullback and the
canonical continuous linear equivalence under the scalar integral bounds. -/
theorem exists_equiv (P : Controlled A a) (Q : Controlled B b) (D : Controlled C d)
    (M : Move B e) (N : Move (B ∘ Prod.swap) i) (h : DoubleBounds dh dg a b d) :
    ∃ (I : Iterations dh dg P Q D M N) (K : DoubleIntegral dh dg A B C)
      (φ : I.LeftLift ≃L[ℂ] I.RightLift),
      (∀ x y, K.form x y = I.left.form (I.fromLeft x) (I.fromLeftDual y)) ∧
      (∀ x y, K.form x y = I.right.form (I.fromRight x) (I.fromRightDual y)) ∧
      ∀ x, φ (I.left.form.ker.mkQ (I.fromLeft x)) = I.right.form.ker.mkQ (I.fromRight x) := by
  obtain ⟨R⟩ := exists_of_bounds P Q D M N h
  obtain ⟨K⟩ := DoubleIntegral.exists_of_bounds P Q D h
  obtain ⟨φ,hφ⟩ := R.identify K R.open_left R.open_right
  exact ⟨R,K,φ,R.fromLeft_pair K,R.fromRight_pair K,hφ⟩

end Iterations
end BMSZ.Analysis
