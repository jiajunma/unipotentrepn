import CombUnipotent.Analysis.HeisenbergFactorsContinuous

/-! # Continuous local sections for real linear symplectic actions -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Canonical
open Siegel

open Principal.Model Topology

variable {T : Type*} [TopologicalSpace T] (E : T → Canonical l)
    (hE : ∀ x, Continuous fun t ↦ (E t).act x)

include hE

theorem a_cont : Continuous fun t ↦ (E t).a :=
  continuous_clm_apply.mpr fun x ↦ (hE (x,0)).fst

theorem b_cont : Continuous fun t ↦ (E t).b :=
  continuous_clm_apply.mpr fun x ↦ (hE (0,x)).fst

theorem c_cont : Continuous fun t ↦ (E t).c :=
  continuous_clm_apply.mpr fun x ↦ (hE (x,0)).snd

variable [LocallyCompactSpace T]

omit hE [LocallyCompactSpace T] [TopologicalSpace T] in
theorem factor_action (t : T) (A : Coord l ≃L[ℝ] Coord l) (ha : ∀ x, A x = (E t).a x)
    (u : Model l) :
    ((E t).openLift A ha).op u = mult (-((E t).lower A))
      (HalfDensity.op A ((Fourier.liftQuarter l).op.symm
        (mult ((E t).upper A) ((Fourier.liftQuarter l).op u)))) := rfl

omit hE in
theorem varying_half (A : T → Coord l ≃L[ℝ] Coord l)
    (hb : Continuous fun t ↦ (A t).toContinuousLinearMap)
    {v : T → Model l} (hv : Continuous v) :
    Continuous fun t ↦ HalfDensity.op (A t) (v t) := by
  let f t := (HalfDensity.op (A t)).toContinuousLinearMap
  have hj : Continuous fun p : Model l × T ↦ f p.2 p.1 :=
    QMat.local_joint (l := l) f (half_strong A hb)
  change Continuous (fun t ↦ f t (v t))
  simpa only [Function.comp_def,id] using hj.comp (hv.prodMk continuous_id)

theorem open_strong (A : T → Coord l ≃L[ℝ] Coord l) (ha : ∀ t x, A t x = (E t).a x)
    (u : Model l) : Continuous fun t ↦ ((E t).openLift (A t) (ha t)).op u := by
  have hb : Continuous fun t ↦ (A t).toContinuousLinearMap :=
    (a_cont E hE).congr fun t ↦ by ext1 x; exact (ha t x).symm
  have hi := inverse_cont A hb
  have hu : Continuous fun t ↦ (E t).upper (A t) := hi.clm_comp (b_cont E hE)
  have hl : Continuous fun t ↦ (E t).lower (A t) := (c_cont E hE).clm_comp hi
  let F := (Fourier.liftQuarter l).op
  let v t := F.symm (mult ((E t).upper (A t)) (F u))
  have hv : Continuous v := F.symm.continuous.comp (mult_cont hu continuous_const)
  simp only [factor_action E]
  have hs := varying_half A hb hv
  exact mult_cont hl.neg hs

theorem local_lift (t₀ : T) (h₀ : ∀ x, (E t₀).act x = x) :
    ∃ (U : Set T), IsOpen U ∧ t₀ ∈ U ∧ ∃ f : U → Implementer l,
      (∀ t : U, (E t).Implements (f t)) ∧ ∀ u, Continuous (fun t ↦ (f t).op u) := by
  let U := {t | IsUnit (E t).a}
  have ho : IsOpen U := Units.isOpen.preimage (a_cont E hE)
  have := ho.locallyCompactSpace
  have h : (E t₀).a = 1 := by
    ext1 x
    exact congrArg Prod.fst (h₀ (x,0))
  let A (t : U) := regular (E t).a t.property
  have ha (t : U) (x) : A t x = (E t).a x := rfl
  refine ⟨U,ho,show IsUnit (E t₀).a by rw [h]; exact isUnit_one,
    fun t : U ↦ (E t).openLift (A t) (ha t),fun _ _ ↦ rfl,?_⟩
  exact open_strong (fun t : U ↦ E t) (fun x ↦ (hE x).comp continuous_subtypeVal) A ha

end Canonical

end BMSZ.Analysis.Heisenberg
