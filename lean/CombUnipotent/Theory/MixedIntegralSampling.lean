import CombUnipotent.Theory.MixedIntegralAtMatrix
import CombUnipotent.Theory.MixedIntegralQuadrature

/-! # The same finite Haar formula for every pair of sections in a finite list -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open Analysis (pureTensor CompletedTensor)
open MeasureTheory InducedUnitary
open MixedIntegral

namespace MixedParameter
namespace Flag
open Module

variable {T : Tower} {C : Charts T} {s : Kind} {z w : Signs} {S R : Stage}
  {P : Submodule ℂ S.V} {hp : Isotropic S.space P} {L : A.Linear}
  {o : hp.adapted.space.gradingSignature = R.signs}
  {e : L.quaternionic = quaternionic S.sig.kind} {n : finrank ℂ P = L.rows.sum}
  {c : S.toClassicalGroup.CoverData} {d : R.toClassicalGroup.CoverData}
  {F : GLUnitary.Family L} {u : Position C S s z} {v : Position C R s w}
  {A : Integration u P} {Z : L.model.U × C.Unip R.rows s w → Action (T.G s z)}

namespace AtMatrix
variable (a : AtMatrix hp o e n c d F u v A Z) (x : L.model.U × C.Unip R.rows s w)

theorem continuous_values (z : (Z x).V) : Continuous (a.values x z) := by
  cases a with
  | plain _ m => exact ((m x).model.realize z).continuous.comp continuous_subtypeVal
  | covered hr _ m =>
    exact (MixedIntegral.forget hr _ _).continuous.comp
      (((m x).model.realize z).continuous.comp continuous_subtypeVal)

variable (B : MixedIntegral.Metric (F.rep x.1)) (D : MixedIntegral.Metric (T.rep s w x.2.val))

set_option maxHeartbeats 1000000 in
theorem integrand_continuous (z t : (Z x).V) :
    Continuous (a.integrand x B D z t) := by
  cases a with
  | plain _ m =>
    let R := (m x).model.sections.picture
    exact R.continuous_coefficient _ (B.product D).continuous_form z t
  | covered hr l m =>
    let R := (m x).model.sections.cover.picture
    have H : (AtMatrix.covered hr l m (e := e)).integrand x B D z t =
        fun k ↦ ((B.covered hr).product D).form.B (R.eval k z) (R.eval k t) :=
      funext fun k ↦ (B.same_product hr D (R.eval k z) (R.eval k t)).symm
    rw [H]
    exact R.continuous_coefficient _ ((B.covered hr).product D).continuous_form z t

theorem gram {ι : Type} [Fintype ι] (z : ι → (Z x).V) :
    ∃ n : ℕ, n ≤ Module.finrank ℝ (ι × ι → ℂ) + 1 ∧
      ∃ (w : Fin n → ℝ) (p : Fin n → compactGroup u),
        (∀ i, 0 < w i) ∧ ∑ i, w i = (Measure.haar (G := compactGroup u)).real Set.univ ∧
        ∀ j k, ∑ i, w i • a.integrand x B D (z j) (z k) (p i) =
          ∫ h, a.integrand x B D (z j) (z k) h ∂Measure.haar := by
  let α := fun h (l : ι × ι) ↦ a.integrand x B D (z l.1) (z l.2) h
  have hc : Continuous α := continuous_pi fun _ ↦ a.integrand_continuous x B D _ _
  obtain ⟨N,hN,y,q,hy,ht,h⟩ := Quadrature.simultaneous Measure.haar α hc
  exact ⟨N,hN,y,q,hy,ht,fun i j ↦ h (i,j)⟩

end AtMatrix
end Flag
end MixedParameter
end BMSZ.Theory
