import CombUnipotent.Analysis.IntegralCompareComputed
import CombUnipotent.Analysis.IntegralTenAssociated

/-! # Additivity for equivariant open surjections of representations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

open MeasureTheory QuotientDual StarExact
universe u
variable {X Y : Type u} {V H K D B : Type*} [Group H] [Group K] [TopologicalSpace K]
  [MeasurableSpace K] [Fintype D] [AddCommGroup V] [Module ℂ V] [AddCommGroup B] [PartialOrder B]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [AddCommGroup Y] [Module ℂ Y]
  [TopologicalSpace Y] {i : K →* H} {P : Paths V H D} {t : H →* (X →L[ℂ] X)}
  {r : H →* (Y →L[ℂ] Y)} {dk : Measure K}
variable [IsTopologicalGroup K] [BorelSpace K] [CompactSpace K] [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]

open InductionStep (kernel_stable)
variable {C : Associated.{u} (Poly V) K B} {v : B}

theorem Computes.exact [IsTopologicalAddGroup X] [T2Space Y]
    (h : Computes P dk i C t v) (q : X →L[ℂ] Y) (ho : IsOpenMap q)
    (hq : Function.Surjective q) (he : ∀ g x, q (t g x) = r g (q x)) :
    ∃ a b, Computes P dk i C (restricted t q.ker (kernel_stable he)) a ∧
      Computes P dk i C r b ∧ v = a+b := by
  have hi := h.1.image q ho hq he
  have hk := h.1.subspace q.ker q.isClosed_ker (kernel_stable he)
  have := hi.group
  have := hi.dual
  have := h.1.dual
  have := h.1.poly
  have := h.1.separated
  obtain ⟨F,hF,hv,rfl⟩ := h.2
  obtain ⟨A,ha,hG⟩ := hF.explicit_image h.1.strong h.1.average q hq he
  have hu := F.preserves_ker q.toLinearMap A.act ha
  have hU := hF.cut_good q.isClosed_ker (kernel_stable he) hu
  obtain ⟨vu,vg,e⟩ := C.short (F.cut_maps q.ker hu).induced
    (F.maps _ _ ha).induced (F.cut_injective _ hu) (F.onto_image _ _ ha)
    (F.graded_exact _ _ ha) ((F.cut_maps _ hu).equivariant hU hF (fun _ _ ↦ rfl))
    ((F.maps _ _ ha).equivariant hF hG (fun k ↦ he (i k))) hv
  exact ⟨_,_,⟨hk,_,hU,vu,rfl⟩,⟨hi,_,hG,vg,rfl⟩,e⟩

end BMSZ.Analysis.SectionTen.Moment.Layers
