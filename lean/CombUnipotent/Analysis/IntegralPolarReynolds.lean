import CombUnipotent.Analysis.IntegralPolarMatrix
import CombUnipotent.Analysis.IntegralFockTopology
import CombUnipotent.Analysis.IntegralFockExtend
import CombUnipotent.Analysis.IntegralFockAverage

/-! # A left invariant integral on polynomial matrix coefficients of the complexification -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

variable {V G E F T : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup T] [Module ℂ T] {Q : ClassicalSpace V} {s : Cover G Q}
  {f : G → E} {h : G → F}

open MeasureTheory

namespace MatrixMap

def scalarSpace (s : Cover G Q) : Submodule ℂ (G → ℂ) where
  carrier := {f | MatrixMap s f}
  zero_mem' := constant 0
  add_mem' := fun ha hb ↦ add ha hb
  smul_mem' := fun c _ hf ↦ smul (constant c) hf

theorem lift_eq (hf : MatrixMap s f) {g k : G} (he : s.rep g = s.rep k) : f g = f k := by
  obtain ⟨P,_,h⟩ := hf
  rw [← h,← h,he]

variable [FiniteDimensional ℂ V]

theorem left (hf : MatrixMap s f) (g : G) : MatrixMap s (fun h ↦ f (g*h)) := by
  obtain ⟨P,hP,hp⟩ := hf
  simp only [← hp,map_mul]
  exact compose _ (fun i ↦ (matrix s).post (i.comp
    (LinearMap.llcomp ℂ V V V (s.rep g).toLinearMap))) hP

theorem reynolds (s : Cover G Q) : ∃ r : Dual ℂ (G → ℂ),
    (∀ c, r (fun _ ↦ c) = c) ∧ ∀ f : G → ℂ, MatrixMap s f → ∀ g : G,
      r (fun h ↦ f (g*h)) = r f := by
  obtain ⟨_,_,_,_,hc⟩ := Q.compact_topology
  let := borel Q.compactGroup
  have : BorelSpace Q.compactGroup := ⟨rfl⟩
  let dk : Measure Q.compactGroup := Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have : IsProbabilityMeasure dk := ⟨Measure.haarMeasure_self⟩
  choose j hj using fun k : Q.compactGroup ↦ s.onto k.val ⟨k.prop.1.1,k.prop.2⟩
  have hi (f : G → ℂ) (hf : MatrixMap s f) : Integrable (fun k ↦ f (j k)) dk := by
    obtain ⟨P,hP,hp⟩ := hf
    obtain ⟨r,hr⟩ := hP.profile LinearMap.id
    change ∀ z, eval z r = P z at hr
    simp only [← hp,hj,← hr]
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    clear hr
    induction r using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact continuous_const
    | add _ _ hi hj => simp only [map_add]; exact hi.add hj
    | mul_X _ i hi => simp only [map_mul,eval_X]; exact hi.mul (hc i)
  let R : Dual ℂ (scalarSpace s) :=
    { toFun f := ∫ k, f.val (j k) ∂dk
      map_add' := fun f g ↦ integral_add (hi _ f.prop) (hi _ g.prop)
      map_smul' := fun c f ↦ integral_smul c (fun k ↦ f.val (j k)) }
  obtain ⟨r,hr⟩ := R.exists_extend (p := scalarSpace s)
  have he (f : G → ℂ) (hf : MatrixMap s f) : r f = ∫ k, f (j k) ∂dk :=
    DFunLike.congr_fun hr ⟨f,hf⟩
  refine ⟨r,fun c ↦ ?_,fun f hf g ↦ ?_⟩
  · rw [he _ (constant c),integral_const,probReal_univ,one_smul]
  obtain ⟨F,hF,h⟩ := hf.translates.post r
  dsimp only at h
  rw [← h g]
  apply hF.compact_eq Q (r f) _ _ (s.compact g)
  intro k hk
  let u : Q.compactGroup := ⟨k,hk⟩
  have hh : s.rep (j u) = k := hj u
  rw [← hh,h,he _ (hf.left _),he _ hf,← integral_mul_left_eq_self (fun x ↦ f (j x)) u]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    hf.lift_eq (by rw [map_mul,hj,hj,hj]; rfl))

end MatrixMap

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
