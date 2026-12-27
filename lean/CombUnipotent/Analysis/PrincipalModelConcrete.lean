import CombUnipotent.Analysis.PrincipalModelSharp
import CombUnipotent.Analysis.PrincipalModelIwasawa

/-!
# Matrix input for the endpoint example

The continuous version uses the two full spaces of left M-invariant
functions. For other realizations, including the smooth spaces, use
Frame.sharp with the two restriction maps.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model
open MeasureTheory Real

namespace Frame

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {B K : Subgroup H} [CompactSpace K] (D : Frame B K)

theorem joint (d : ℝ) : Continuous (fun p : H × C(K,ℂ) ↦ D.translate d p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let r : (H × C(K,ℂ)) × K → H := fun z ↦ (z.2 : H)*z.1.1
  have hr : Continuous r := (continuous_subtypeVal.comp continuous_snd).mul
    (continuous_fst.comp continuous_fst)
  exact (Real.continuous_exp.comp (continuous_const.mul (D.cont_height.comp hr))).ofReal.mul
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (D.cont_κ.comp hr)))

theorem joint_sections {M : Subgroup K} (L : D.Levi M) (d : ℝ) :
    Continuous (fun p : H × sections M ↦
      (⟨D.translate d p.1 p.2,D.translate_mem M L p.2.property d p.1⟩ : sections M)) :=
  ((D.joint d).comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

end Frame

namespace Frame.Levi

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {B K : Subgroup H} [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {D : Frame B K} {M : Subgroup K} (L : D.Levi M) (R : Roots D)

include L R in
theorem characters (m : M) (b : B) :
    ∃ q : Quat, D.act ((m.val : H) * b) (first e) = first q ∧
      D.weight b * ‖det q‖⁻¹ = exp (D.u b) ∧
      D.weight b * ‖det q‖ = exp (5 * D.u b) := by
  obtain ⟨q,hq⟩ := L.stabilizes m
  have hu : size q = 1 := by rw [← energy_first,← hq,D.compact,energy_first,size_e]
  have h : D.height b = D.u b := by
    have hb : D.β b = b := by simpa using D.read_β b 1
    rw [height,hb]
  refine ⟨exp (D.u b) • q,?_,by simpa only [h,one_mul] using R.normalization b q hu⟩
  have hs (c : ℝ) (a : Quat) : first (c • a) = c • first a := by simp [first]
  rw [map_mul,mul_apply_eq_comp,D.line,hs,map_smul,hq,hs]

end Frame.Levi

namespace Witt.Data

variable {G H J F V : Type*} [Group G] [Group H]
  [TopologicalSpace J] [CompactSpace J]
  [AddCommGroup F] [AddCommGroup V] [Module ℂ F] [Module ℂ V]
  [TopologicalSpace F] [TopologicalSpace V]
  [Module ℝ F] [Module ℝ V] [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [ContinuousSMul ℂ F] [ContinuousSMul ℂ V]
  [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {B K : Subgroup H} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (A : Data B K) (L : Subgroup K)
  (dk : Measure K) [IsProbabilityMeasure dk] [dk.IsMulRightInvariant]
  {dh : Measure H} {c : ℝ} (S : Cartan (n := 1) dh (source.jacobian c))
  {W : G × H → Pairing F V}

open BMSZ.Analysis.Principal.Model.Frame

theorem sharp (hc₀ : 0 < c) (hS : Measurable S.coord)
    (hR : ∀ g, ∃ k l : K, g = k * A.matrices.frame.a (S.coord g 0) * l)
    (hs : HC (2/2) 4 3 (fun r : Coord 1 ↦
      A.matrices.sphericalFunction dk (A.matrices.frame.a (r 0))))
    {Ξ : Coord 2 → ℝ} (hc : HC (2/2) 4 7 Ξ)
    (T : G → Coord 2) (he : T 1 = 0) (ht : ∀ t : ℝ, 1 ≤ t → ∃ g, T g = wall t)
    (M : Move W 1)
    (Z : OscillatorChart J 24 W 2 8 6 (T ∘ Prod.fst) (S.coord ∘ Prod.snd))
    (hw : ∀ y v, Measurable fun h ↦ W (1,h) y v)
    (y : F) (v : V)
    (hv : Vacuum.Spherical (fun a ↦ W a y v))
    (hW : ∀ a, ∃ ζ, ‖ζ‖ = 1 ∧ Vacuum.CartanValue 2 0 2
      (T a.1) (S.coord a.2) ζ (W a y v)) :
    ∃ (p : Seminorm ℂ (CompletedTensor (sections L) F))
      (q : Seminorm ℂ (CompletedTensor (sections L) V)) (C : ℝ)
      (I : MatrixIntegral dh
        (A.matrices.frame.coefficient dk (sections L).subtypeL (sections L).subtypeL)
        (fun h ↦ W (1,h)) p q C), 0 < C ∧
      IsGreatest {η : ℝ | Nonempty (ReducedBound I.form
        (fun g ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ (sections L)) (M.left g)) T 2 η Ξ)}
        (-2) :=
  A.matrices.frame.sharp A.matrices.roots dk S hc₀ hS hR hs hc
    (sections L).subtypeL (sections L).subtypeL
    ⟨⟨1,one_mem L⟩,rfl⟩ ⟨⟨1,one_mem L⟩,rfl⟩ T he ht M Z hw y v hv hW

end Witt.Data
end BMSZ.Analysis.Principal.Model
