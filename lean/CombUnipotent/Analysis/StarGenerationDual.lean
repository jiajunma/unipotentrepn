import CombUnipotent.Analysis.IntegralTenChain
import CombUnipotent.Analysis.PositivePeterSeparation

/-! # Descending chains from the compact finite module of the paired representation -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open SectionTen SectionTen.InductionStep SectionTen.Moment MeasureTheory Topology QuotientDual
open scoped Classical

variable {G K X Y : Type*} [Group G] [Group K]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {t : G →* X →L[ℂ] X} {r : G →* Y →L[ℂ] Y} {M : Pairing X Y}
  [TopologicalSpace K] [MeasurableSpace K] {dk : Measure K} {i : K →* G}

namespace CompactSource

variable (c : CompactSource dk i t r M)

/-- The annihilator inside the paired representation with its smooth topology. -/
def ann (c : CompactSource dk i t r M) (S : Invariant t) : Invariant r :=
  ⟨⨅ x : S.val, LinearMap.ker (M x), by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun x ↦ isClosed_eq
      (c.paired.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const, by
    intro g y hy
    simp only [Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall] at hy ⊢
    intro x hx
    rw [c.paired.adjoint]
    exact hy _ (S.prop.2 _ _ hx)⟩

theorem mem_ann {S : Invariant t} {y} :
    y ∈ (c.ann S).val ↔ ∀ x ∈ S.val, M x y = 0 := by
  simp only [ann,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]

include c in
theorem represent (L : X →L[ℂ] ℂ) {κ : K → ℂ} (hk : Continuous κ) (hf : FiniteKernel κ) :
    ∃ y, ∀ x, M x y = ∫ k, κ k * L (t (i k)⁻¹ x) ∂dk := by
  obtain ⟨S,hS,h⟩ := c.finite _ hk hf
  obtain ⟨z,hz⟩ := c.paired.interpolate S L.toLinearMap
  obtain ⟨y,hy⟩ := c.weak _ hk z
  refine ⟨y,fun x ↦ ?_⟩
  obtain ⟨v,hv,hv'⟩ := h x
  let P : X →L[ℂ] ℂ := ⟨M.flip z,c.paired.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let Q : Y →L[ℂ] ℂ := ⟨M x,c.paired.continuous.comp (continuous_const.prodMk continuous_id)⟩
  change Q y = _
  rw [hy,← hv' L,← show M v z = L v from hz v hv]
  change _ = P v
  rw [hv']
  exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦
    congrArg (κ k * ·) (c.paired.adjoint (i k) x z))

variable [PolynormableSpace ℂ X] [CompactSpace K] [BorelSpace K] [IsFiniteMeasure dk]
  [dk.IsOpenPosMeasure] [IsTopologicalGroup K] [T2Space K]

theorem separates (S : Invariant t) {x : X} (hx : x ∉ S.val) :
    ∃ y ∈ (c.ann S).val, M x y ≠ 0 := by
  have := separating_quotient S.prop.1
  have hn : S.val.mkQL x ≠ 0 := fun h ↦ hx ((Submodule.Quotient.mk_eq_zero _).mp h)
  obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
  let P := L.comp S.val.mkQL
  by_contra! e
  have hm (κ : K → ℂ) (hk : Continuous κ) (hf : FiniteKernel κ) :
      (∫ k, κ k * P (t (i k)⁻¹ x) ∂dk) = 0 := by
    obtain ⟨y,hy⟩ := c.represent P hk hf
    rw [← hy]
    apply e y
    refine (c.mem_ann).mpr fun v hv ↦ ?_
    rw [hy]
    have h₀ (k : K) : P (t (i k)⁻¹ v) = 0 := by
      have hq : S.val.mkQL (t (i k)⁻¹ v) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (S.prop.2 _ _ hv)
      exact (congrArg L hq).trans (map_zero _)
    simp only [h₀,mul_zero,integral_zero]
  have ht := OpenCell.Kernels.detect (OpenCell.Kernels.separates_compact K)
    (P.continuous.comp (c.inverse x)) hm 1
  simp only [Function.comp_apply,map_one,inv_one] at ht
  exact hL ht

theorem strict_anti : StrictAnti c.ann := by
  intro S T h
  apply lt_iff_le_not_ge.mpr
  constructor
  · intro x hx
    exact (c.mem_ann).mpr fun y hy ↦ (c.mem_ann).mp hx y (h.le hy)
  · intro he
    obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_lt (show S.val < T.val from h)
    obtain ⟨y,hy,hxy⟩ := c.separates S hx'
    exact hxy ((c.mem_ann).mp (he hy) x hx)

include c in
theorem artinian (ha : ACC r) : WellFounded ((· < ·) : Invariant t → Invariant t → Prop) :=
  (InvImage.wf c.ann ha).mono (fun _ _ h ↦ c.strict_anti h)

variable {V J : Type*} [AddCommGroup V] [Module ℂ V] [Fintype J]
  {P : Paths V G J} {F : Layers V Y}
  [PolynormableSpace ℂ Y] [T2Space Y] [dk.IsMulRightInvariant] [dk.IsInvInvariant]

include c in
theorem artinian_of_good (h : Layers.Good P i r F) :
    WellFounded ((· < ·) : Invariant t → Invariant t → Prop) := by
  have hs (y) : Continuous fun k ↦ r (i k)⁻¹ y := by
    simpa only [Function.comp_def,map_inv] using (c.strong y).comp continuous_inv
  refine c.artinian (acc_of_good (dk := dk) h hs (OpenCell.Kernels.separates_compact K) ?_)
  intro f hf y
  obtain ⟨z,hz⟩ := c.weak (fun k ↦ f k⁻¹) ((show Continuous f from hf).comp continuous_inv) y
  refine ⟨z,fun L ↦ ?_⟩
  rw [hz]
  simpa only [map_inv,inv_inv] using
    (integral_inv_eq_self (fun k ↦ f k * L (r (i k)⁻¹ y)) dk)

end CompactSource

end BMSZ.Analysis.StarExact
