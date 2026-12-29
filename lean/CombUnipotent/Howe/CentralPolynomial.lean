import CombUnipotent.Analysis.ThetaLength
import CombUnipotent.Analysis.NativeFullAdmissible

/-!
# A monic identity on the complete smooth representation

Saturate one finite generating space under operators commuting with
the compact group. Its characteristic polynomial kills the generators.
The closed invariant kernel contains all their derivatives and hence
the dense subspace of compact finite vectors.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open LinearMap Polynomial
attribute [local instance] dk_compact dk_count dk_right dk_inv dk_finite dk_open

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {T : Module.End ℂ E}

theorem polynomial_continuous [ContinuousSMul ℂ E] (hc : Continuous T) (p : ℂ[X]) :
    Continuous (aeval T p) := by
  have hp (n : ℕ) : Continuous (T ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact continuous_id
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp hc
  induction p using Polynomial.induction_on' with
  | add p q ha hb => rw [map_add]; exact ha.add hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,aeval_X_pow]
    exact continuous_const.smul (hp n)

variable {S : ClassicalGroup} {d : S.CoverData}
  {π : S.G →* (E →L[ℂ] E)}

theorem central_polynomial (a : CasselmanWallach d π) (hc : Continuous T)
    (he : ∀ g, Commute T (π g).toLinearMap) :
    ∃ p : ℂ[X], p.Monic ∧ aeval T p = 0 := by
  have := a.poly
  have := a.separated
  have := Analysis.SectionTen.Moment.separating (X := E)
  let w := a.toSmoothModerate.weakAction
  let D := derivative d w
  obtain ⟨B,hB⟩ := a.length
  have acc := hB.acc
  rw [differential_unique (d := d) B D] at acc
  obtain ⟨U,hU,hf,hg⟩ := Theta.generating_space d D
    (Theory.GoodIntegral.Generation.relations d w) acc
  have ha : FiniteTypes (Analysis.SectionTen.HarishChandra.action S.native.K.subtype π) :=
    finite_types a.admissible (fun x ↦ (a.strong x).comp continuous_subtypeVal)
  obtain ⟨R,hR,hu,hs⟩ := ha.saturate U hU
  have hr := hs T (fun k ↦ he k.val)
  let L := T.restrict hr
  let p := L.charpoly
  refine ⟨p,L.charpoly_monic,?_⟩
  let N := LinearMap.ker (aeval T p)
  have hn : IsClosed (N : Set E) := isClosed_eq (polynomial_continuous hc p) continuous_const
  have hi (g) (x : E) (hx : x ∈ N) : π g x ∈ N := by
    have eq := eval_intertwine (π g).toLinearMap (M := ⊤) (A := T) (B := T)
      (fun _ _ ↦ Submodule.mem_top) (fun y _ ↦ DFunLike.congr_fun (he g).symm.eq y) p
      (x := x) Submodule.mem_top
    rw [show aeval T p x = 0 from hx,map_zero] at eq
    exact eq.symm
  have hk : U ≤ N := by
    intro x hx
    have e := eval_intertwine (M := ⊤) (A := L) (B := T) R.subtype
      (fun _ _ ↦ Submodule.mem_top) (fun _ _ ↦ rfl) p (x := ⟨x,hu hx⟩) Submodule.mem_top
    rw [show aeval L p = 0 from L.aeval_self_charpoly,LinearMap.zero_apply,map_zero] at e
    exact e.symm
  have hb := D.stable hn hi
  have hall (n : ℕ) : spaces D.act U n ≤ N := by
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      cases n with
      | zero => exact hk
      | succ n =>
        apply rise_le ih
        intro v x hx
        rw [Differential.act_apply]
        exact N.sum_mem fun j _ ↦ N.smul_mem _ (hb j x (ih hx))
  have hf' : finiteSpace S.native.K.subtype π ≤ N := by
    intro x hx
    obtain ⟨n,hx'⟩ := (Theta.mem_generated d D).mp (hg hx)
    exact hall n hx'
  exact LinearMap.ext fun x ↦ show x ∈ N from closure_minimal hf' hn
    (a.toSmoothModerate.compact_dense x)

end BMSZ.Howe.Scale
