import CombUnipotent.Analysis.IntegralMarkResult

/-! # Traces on exact sequences and orthogonal modules -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}


def Preserves (p : Module.End ℂ V) (U : Submodule ℂ V) := ∀ x ∈ U, p x ∈ U

def restricted (h : Preserves p U) : Module.End ℂ U := p.restrict (p := U) (q := U) h

open scoped Classical in
def tr (p : Module.End ℂ V) (U : Submodule ℂ V) :=
  if h : Preserves p U then LinearMap.trace ℂ U (restricted h) else 0

omit [FiniteDimensional ℂ V] in
theorem Preserves.trace (h : Preserves p U) :
    tr p U = LinearMap.trace ℂ U (restricted h) := by rw [tr,dite_eq_left h]

theorem trace_exact (hu : Preserves p U) (ha : Preserves p A) (hle : A ≤ U)
    (π : U →ₗ[ℂ] W) (hπ : Function.Surjective π) (hk : ∀ x : U, π x = 0 ↔ x.val ∈ A)
    (hc : ∀ x : U, π (restricted hu x) = q (π x)) :
    tr p U = tr p A + LinearMap.trace ℂ W q := by
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (range_eq_top.mpr hπ)
  have hσ (x : W) : π (s x) = x := LinearMap.congr_fun hs x
  let i := Submodule.inclusion hle
  let r : U →ₗ[ℂ] A := (U.subtype ∘ₗ (LinearMap.id - s ∘ₗ π)).codRestrict A
    (fun x ↦ (hk (x-s (π x))).mp (by rw [map_sub,hσ,sub_self]))
  let l := restricted hu
  have hr : i ∘ₗ (r ∘ₗ l) + s ∘ₗ (π ∘ₗ l) = l := by
    apply LinearMap.ext
    intro x
    exact sub_add_cancel (l x) (s (π (l x)))
  have hl : (r ∘ₗ l) ∘ₗ i = restricted ha := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (l (i x) - s (π (l (i x)))).val = p x
    rw [(hk (l (i x))).mpr (ha _ x.prop),map_zero,sub_zero]
    rfl
  have hq : (π ∘ₗ l) ∘ₗ s = q := LinearMap.ext fun x ↦ (hc (s x)).trans (by rw [hσ])
  rw [hu.trace,ha.trace,← hl,← hq,trace_comp_comm' i,trace_comp_comm' s,← map_add,hr]

theorem trace_image (hu : Preserves p U) (ha : Preserves p A) (hz : Preserves q Z)
    (hle : A ≤ U) (π : V →ₗ[ℂ] W) (hπ : ∀ x ∈ U, π x ∈ Z)
    (hs : ∀ y ∈ Z, ∃ x ∈ U, π x = y) (hk : ∀ x ∈ U, π x = 0 ↔ x ∈ A)
    (hc : ∀ x ∈ U, π (p x) = q (π x)) : tr p U = tr p A + tr q Z := by
  rw [hz.trace]
  refine trace_exact hu ha hle (π.restrict (p := U) (q := Z) hπ) ?_ ?_
    (fun x ↦ Subtype.ext (hc x x.prop))
  · intro y
    obtain ⟨x,hx,h⟩ := hs _ y.prop
    exact ⟨⟨x,hx⟩,Subtype.ext h⟩
  · intro x
    exact ⟨fun h ↦ (hk x x.prop).mp (congrArg Subtype.val h),
      fun h ↦ Subtype.ext ((hk x x.prop).mpr h)⟩

theorem trace_orthogonal (B : LinearMap.BilinForm ℂ V) (h : B.Nondegenerate)
    (hb : ∀ x y, B (p x) y + B x (p y) = 0) :
    LinearMap.trace ℂ V p = 0 := by
  let i := B.toDual h
  have ht : i.conj p = -p.dualMap := by
    ext x y
    obtain ⟨x,rfl⟩ := i.surjective x
    change i (p (i.symm (i x))) y = _
    rw [LinearEquiv.symm_apply_apply]
    exact eq_neg_of_add_eq_zero_left (hb x y)
  have hv := congrArg (LinearMap.trace ℂ (Module.Dual ℂ V)) ht
  rw [trace_conj',map_neg,LinearMap.dualMap_def,trace_transpose'] at hv
  exact (mul_eq_zero.mp (show (2:ℂ) * LinearMap.trace ℂ V p = 0 by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hv)).resolve_left (by norm_num)

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
