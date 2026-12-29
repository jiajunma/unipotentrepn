import CombUnipotent.Howe.PairNativeColumns
import CombUnipotent.Analysis.OpenCellCompactTranspose

/-!
# The actual finite tensor attached to a compact-finite vector

Interpolate on the range of a single compact average in the input.
Its coordinate functionals are restrictions of the smooth pairing.
A second average in the contragredient gives the required vectors.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual StarExact.Decay BMSZ.Howe MeasureTheory OpenCell.Frechet
open Theory.GoodIntegral.OscillatorChoice.Rallis.Ladder

attribute [local instance] dk_compact dk_count dk_open dk_finite dk_right dk_inv Two.model_poly

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y : Action S.G} {J : Pairing X.V U.V}
  (a : Contragredient P.source (operators X) (operators U) J)
  (b : P.howePair.Joint U Y)

include a

theorem compact_interpolation {κ : A.native.K → ℂ} (hc : Continuous κ) (hf : FiniteKernel κ)
    (V : Submodule ℂ U.V) [FiniteDimensional ℂ V] (D : V →ₗ[ℂ] ℂ) :
    ∃ x : X.V, ∀ (u : U.V) (v : V),
      (∀ L : U.V →L[ℂ] ℂ, L v = ∫ k, κ k * L (operators U (A.native.K.subtype k)⁻¹ u) ∂A.dk) →
      J x u = D v := by
  obtain ⟨L,hL⟩ := D.exists_extend
  obtain ⟨y,hy⟩ := (OpenCell.Compact.flip_paired a.pairing).interpolate V L
  obtain ⟨r,_,hr⟩ := forward_average a.left hc hf
  refine ⟨r y,fun u v hv ↦ ?_⟩
  let M : X.V →L[ℂ] ℂ := ⟨J.flip u,a.pairing.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let N : U.V →L[ℂ] ℂ := ⟨J y,a.pairing.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have e (k : A.native.K) :
      M (κ k • operators X k.val y) = κ k * N (operators U (A.native.K.subtype k)⁻¹ u) := by
    rw [map_smul,smul_eq_mul]
    change κ k * J (operators X k.val y) u = κ k * J y (operators U (A.native.K.subtype k)⁻¹ u)
    rw [a.pairing.adjoint,inv_inv]
    rfl
  have hi : J (r y) u = N v := by
    change M (r y) = N v
    rw [(hr y M).2,hv]
    exact integral_congr_ae (Filter.Eventually.of_forall e)
  exact hi.trans ((hy v v.prop).trans (DFunLike.congr_fun hL v))

theorem joint_expansion (hy : CasselmanWallach P.target (operators Y)) (w : Model P.dim)
    (hw : FiniteOrbit A.native.K.subtype P.sourceOperators w) :
    ∃ (n : ℕ) (x : Fin n → X.V) (y : Fin n → Y.V),
      ∀ u, b.B u w = ∑ i, J (x i) u • y i := by
  have := hy.poly
  have := Moment.separating (X := Y.V)
  obtain ⟨κ,hc,hf,h⟩ := finite_reproduced A.dk A.native.K.subtype
    P.sourceOperators w (P.sourceStrong w) hw
  obtain ⟨V,hV,hv⟩ := a.right.admissible κ hc hf
  let d := Module.finBasis ℂ V
  choose x hx using fun i ↦ compact_interpolation (P := P) a hc hf V (d.coord i)
  refine ⟨_,x,fun i ↦ b.B (d i).val w,fun u ↦ ?_⟩
  obtain ⟨v,hv,he⟩ := hv u
  have e : b.B u w = b.B v w := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro M
    let D : U.V →L[ℂ] Y.V := ⟨b.B.flip w,b.continuous_left w⟩
    let C : Model P.dim →L[ℂ] Y.V := ⟨b.B u,b.continuous_right u⟩
    change (M.comp C) w = (M.comp D) v
    rw [h,he]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    exact congrArg (fun z ↦ κ k * M z) (b.source_act k.val u w)
  let z : V := ⟨v,hv⟩
  let L := (b.B.flip w).comp V.subtype
  have hd (i) : J (x i) u = d.repr z i := hx i u z he
  refine e.trans ?_
  simp only [hd]
  exact (show (∑ i, d.repr z i • L (d i)) = L z from by
    simpa only [map_sum,map_smul] using congrArg L (d.sum_repr z)).symm

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
