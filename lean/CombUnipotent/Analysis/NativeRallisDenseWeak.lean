import CombUnipotent.Analysis.StarGenerationClosure

/-! # A dense injection preserves the measured weak cycle -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open Module BMSZ.Orbit BMSZ.Orbit.SYD Moment StarExact QuotientDual MeasureTheory
open scoped Classical

universe u

variable {V K D I : Type*} [AddCommGroup V] [Module ℂ V]
  [Group K] [Group D] [Fintype I] {P : Paths V D I} {i : K →* D}
  {X Y : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [PolynormableSpace ℂ Y] [T2Space Y]
  {t : D → X →L[ℂ] X} {r : D →* Y →L[ℂ] Y}
  {xs : DualPart} {O : OrbitRanks V xs} {A : WeakAC.{u} D}
  {d : X →L[ℂ] Y}

namespace WeakAC

variable [TopologicalSpace K] [MeasurableSpace K] [CompactSpace K] [OpensMeasurableSpace K]
  [MeasurableInv K] [ContinuousInv K] {dk : Measure K}
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  {Z : Type*} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {ρ : D → Z →L[ℂ] Z} {M : Pairing Y Z}

theorem Filtered.eq_of_dense [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
    (h : A.Filtered P i O) {a b} (hx : A.has t a) (hy : A.has r b)
    (c : CompactSource dk i r ρ M)
    (hk : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (hi : Function.Injective d) (hd : DenseRange d) (he : ∀ g x, d (t g x) = r g (d x)) :
    a = b := by
  have := T2Space.of_injective_continuous hi d.continuous
  obtain ⟨F,hF⟩ := h.filtration hx
  obtain ⟨_,hr⟩ := h.filtration hy
  obtain ⟨B,_⟩ := hr.differential
  obtain ⟨m,hm⟩ := h.on_closure hx hy hF B c hk hi he
  let S := d.range.topologicalClosure
  have hall (y : Y) : y ∈ S := hd y
  let e : S ≃L[ℂ] Y :=
    { S.subtypeL with
      invFun := fun y ↦ ⟨y,hall y⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_id.subtype_mk hall }
  exact A.equiv hm hy e (fun _ _ ↦ rfl)

end WeakAC
end BMSZ.Analysis.SectionTen
