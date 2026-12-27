import CombUnipotent.Analysis.HeisenbergExistence
import CombUnipotent.Analysis.QuaternionPairContinuous

/-! # Schwartz continuity of the linear and quadratic factors -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Siegel
open Principal.Model QMat Topology Filter

variable {T : Type*} [TopologicalSpace T]

theorem inverse_cont (A : T → Coord l ≃L[ℝ] Coord l)
    (h : Continuous fun t ↦ (A t).toContinuousLinearMap) :
    Continuous fun t ↦ (A t).symm.toContinuousLinearMap := by
  let U t := (ContinuousLinearEquiv.unitsEquiv ℝ (Coord l)).symm (A t)
  have hU : Continuous U :=
    Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr h
  exact Units.continuous_val.comp hU.inv

theorem half_strong (A : T → Coord l ≃L[ℝ] Coord l)
    (h : Continuous fun t ↦ (A t).toContinuousLinearMap) (u : Model l) :
    Continuous fun t ↦ HalfDensity.op (A t) u := by
  have hi := inverse_cont A h
  have hs : Continuous (fun t ↦ HalfDensity.scalar (A t)) :=
    Complex.continuous_ofReal.comp (Continuous.sqrt
      (ContinuousLinearMap.continuous_det.comp hi).abs)
  exact hs.smul (Pullback.strong (fun t ↦ (A t).symm) u hi h)

variable [LocallyCompactSpace T]

set_option maxHeartbeats 500000 in
theorem pull_cont (A : T → Coord l ≃L[ℝ] Coord l)
    (h : Continuous fun t ↦ (A t).toContinuousLinearMap)
    {u : T → Model l} (hu : Continuous u) :
    Continuous fun t ↦ SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A t) (u t) :=
by
  let f (t : T) : Model l →L[ℂ] Model l :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A t)
  have hs (v : Model l) : Continuous (fun t ↦ f t v) :=
    Pullback.strong A v h (inverse_cont A h)
  have hc : Continuous (fun p : Model l × T ↦ f p.2 p.1) := local_joint (l := l) f hs
  change Continuous (fun t ↦ f t (u t))
  simpa only [Function.comp_def,id] using hc.comp (hu.prodMk continuous_id)

def along (a : ℝ) (A : Coord l ≃L[ℝ] Coord l) (u : Model l) : Model l :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A
    (mult (a • (1 : Endo l)) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm u))

theorem along_cont (a : ℝ) (A : T → Coord l ≃L[ℝ] Coord l)
    (h : Continuous fun t ↦ (A t).toContinuousLinearMap)
    {u : T → Model l} (hu : Continuous u) :
    Continuous fun t ↦ along a (A t) (u t) :=
  pull_cont A h ((mult _).continuous.comp (pull_cont _ (inverse_cont A h) hu))

theorem along_apply (a : ℝ) (A : Coord l ≃L[ℝ] Coord l) (u : Model l) (x : Coord l) :
    along a A u x = chi (a * dot (A x) (A x) * (1/2)) * u x := by
  change mult _ _ (A x) = _
  rw [mult_apply]
  change chi (dot (a • A x) (A x) * (1/2)) * u (A.symm (A x)) = _
  rw [smul_dot,A.symm_apply_apply]

def regular (A : Endo l) (h : IsUnit A) : Coord l ≃L[ℝ] Coord l :=
  ContinuousLinearEquiv.ofUnit h.unit

theorem regular_eq (A : Endo l) (h : IsUnit A) :
    (regular A h).toContinuousLinearMap = A := h.unit_spec

theorem mult_cont {C : T → Endo l} (h : Continuous C)
    {u : T → Model l} (hu : Continuous u) : Continuous fun t ↦ mult (C t) (u t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let A s : Endo l := 1 + (C s - C t)
  let B s : Endo l := 1 - (C s - C t)
  let U := {s | IsUnit (A s)} ∩ {s | IsUnit (B s)}
  have ha : Continuous A := continuous_const.add (h.sub continuous_const)
  have hb : Continuous B := continuous_const.sub (h.sub continuous_const)
  have ho : IsOpen U := (Units.isOpen.preimage ha).inter (Units.isOpen.preimage hb)
  have ht : t ∈ U := by simp [U,A,B]
  refine ContinuousOn.continuousAt ?_ (ho.mem_nhds ht)
  rw [continuousOn_iff_continuous_domRestrict]
  have := ho.locallyCompactSpace
  let F (s : U) := regular (A s) s.property.1
  let G (s : U) := regular (B s) s.property.2
  have hf : Continuous fun s ↦ (F s).toContinuousLinearMap := ha.comp continuous_subtypeVal
  have hg : Continuous fun s ↦ (G s).toContinuousLinearMap := hb.comp continuous_subtypeVal
  refine (along_cont (1/4) F hf (along_cont (-1/4) G hg
    ((mult (C t)).continuous.comp (hu.comp continuous_subtypeVal)))).congr ?_
  intro s
  ext x
  change along _ _ (along _ _ (mult (C t) (u s))) x = mult (C s) (u s) x
  rw [along_apply,along_apply,mult_apply,mult_apply,← mul_assoc,← mul_assoc,← chi_add,← chi_add]
  congr 2
  let y := (C s - C t) x
  have hf' : F s x = x+y := rfl
  have hg' : G s x = x-y := rfl
  have ey : C s x = C t x + y := by simp [y]
  rw [hf',hg',sub_eq_add_neg]
  simp only [quadratic,ey,dot_add,add_dot,dot_comm x y,
    show ∀ v w : Coord l, dot (-v) w = -dot v w by
      intros; simp [dot,Finset.sum_neg_distrib],
    show ∀ v w : Coord l, dot v (-w) = -dot v w by
      intros; simp [dot,Finset.sum_neg_distrib]]
  ring

end Siegel

end BMSZ.Analysis.Heisenberg
