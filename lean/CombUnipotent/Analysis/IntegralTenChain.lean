import CombUnipotent.Analysis.IntegralTenGradedSub

/-! # The ascending chain condition on the actual smooth representation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]
  {V J : Type*} [AddCommGroup V] [Module ℂ V] {F : Layers V X}
variable [TopologicalSpace X] {t : G →* (X →L[ℂ] X)}
  {K : Type*} [Group K] {i : K →* G} {P : Paths V G J} [Fintype J]
variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
variable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [T2Space X]
  (h : Layers.Good P i t F)
  (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
  (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)

include hs hsep in
theorem closed_span (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (S T : Invariant t) (h : ∀ x ∈ S.val, FiniteOrbit i t x → x ∈ T.val) :
    S ≤ T := by
  have := separating (X := X)
  have := separating_quotient T.prop.1
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero T.val).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  let M := L.comp T.val.mkQL
  have hm (κ : K → ℂ) (hk : Continuous κ) (hf : FiniteKernel κ) :
      (∫ k, κ k * M (t (i k)⁻¹ x) ∂dk) = 0 := by
    obtain ⟨v,hv,he⟩ := orbit_of_average hs ha hk hf x
    have hq : S.val.mkQL v = 0 := by
      have := separating_quotient S.prop.1
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      intro f
      rw [map_zero,show f (S.val.mkQL v) = _ from he (f.comp S.val.mkQL)]
      have hz (k : K) : S.val.mkQL (t (i k)⁻¹ x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (S.prop.2 _ x hx)
      simp only [ContinuousLinearMap.comp_apply,hz,map_zero,mul_zero,integral_zero]
    have ht : T.val.mkQL v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (h _ ((Submodule.Quotient.mk_eq_zero S.val).mp hq) hv)
    exact (he M).symm.trans ((congrArg L ht).trans (map_zero _))
  have ht := OpenCell.Kernels.detect hsep (M.continuous.comp (hs x)) hm 1
  simp only [Function.comp_apply,map_one,inv_one] at ht
  exact ht

include h hs hsep in
theorem strict (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ}) :
    StrictMono (graded h) := by
  intro M N hmn
  refine lt_iff_le_not_ge.mpr ⟨firstTerms_le (F := F) hmn.le,fun e ↦ ?_⟩
  refine hmn.not_ge (closed_span hs hsep ha N M fun x hx hfin ↦ ?_)
  obtain ⟨n,hn⟩ := h.exhaustive x hfin
  exact recover hmn.le e n hn hx

include h hs hsep in
theorem acc_of_good (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ}) : ACC t := by
  have := (graded_noetherian h).wf
  exact (InvImage.wf (graded h) (wellFounded_gt (α := Submodule (Poly V) F.Gr))).mono
    (fun a b (hab : b < a) ↦ strict h hs hsep ha hab)

variable [FirstCountableTopology X] [SecondCountableTopology K]

include h hs hsep dk in
theorem noetherian
    (hc : @CompleteSpace X (IsTopologicalAddGroup.rightUniformSpace _)) : ACC t := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  exact acc_of_good h hs hsep (accepts_compact (dk := dk) (i := fun k ↦ (i k)⁻¹) hs)

end InductionStep

end BMSZ.Analysis.SectionTen
