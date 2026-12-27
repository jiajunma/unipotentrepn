import CombUnipotent.Cayley.ConjugateReading

/-! # Transport of the full differential condition of Definition 4.2 along an orbit -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind}
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis.SectionTen.Moment.Cycle BMSZ.Orbit.MYD
variable {G : Type*} [Group G] {p : PolarOrbit.Cover G C}
  {E : ILS} {η : G →* ℂ} {χ : G → ℂ}
variable {x y : Module.End ℂ V} {g i : G} (hg : (p.rep g).conj x = y)
open PolarOrbit.Infinitesimal
variable {a : V ≃ₗ[ℂ] V} {q : Module.End ℂ V}

omit [FiniteDimensional ℂ V]

theorem conjugate_central (ha : a ∈ C.complexK) (he : a.conj x = y)
    (hq : q ∈ central C x) : a.conj q ∈ central C y := by
  rw [mem_central] at hq ⊢
  rw [← he]
  exact ⟨C.conj_mem_k ha hq.1,hq.2.map (a.conjAlgEquiv ℂ)⟩

theorem central_map (ha : a ∈ C.complexK) (he : a.conj x = y) :
    (central C x).map a.conj.toLinearMap = central C y := by
  apply le_antisymm
  · rintro _ ⟨q,hq,rfl⟩
    exact conjugate_central ha he hq
  intro q hq
  have h' : a.symm.conj y = x := by rw [← he]; exact a.conj.symm_apply_apply _
  exact ⟨_,conjugate_central (C.complexK.inv_mem ha : a.symm ∈ _) h' hq,
    a.conj.apply_symm_apply _⟩

theorem tr_forward (ha : a ∈ C.complexK) (he : a.conj x = y)
    (hq : q ∈ central C x) :
    tr (ad (a.conj q)) (central C y) = tr (ad q) (central C x) := by
  let j := a.conj.ofSubmodules _ _ (central_map ha he)
  have hu := central_ad hq
  have hv := central_ad (conjugate_central ha he hq)
  rw [hu.trace,hv.trace,← trace_conj' (restricted hu) j]
  apply congrArg
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := j.surjective w
  rw [LinearEquiv.conj_apply_apply,j.symm_apply_apply]
  apply Subtype.ext
  let f := a.conjAlgEquiv ℂ
  change f q * f v.val - f v.val * f q = f (q * v.val - v.val * q)
  rw [map_sub,map_mul,map_mul]

include hg

theorem curve_back {l : ℂ → G} (hh : Curve p y q l) :
    Curve p x ((p.rep g).symm.conj q) (fun z ↦ g⁻¹ * l z * g) where
  origin := by rw [hh.origin,mul_one,inv_mul_cancel]
  central z := central_back hg (hh.central z)
  velocity v φ := by
    have h (z : ℂ) : p.rep (g⁻¹*l z*g) v =
        (p.rep g).symm (p.rep (l z) (p.rep g v)) := by
      rw [← intertwine_back p g (l z) v,LinearEquiv.symm_apply_apply]
    simp only [h]
    exact hh.velocity (p.rep g v) (φ ∘ₗ (p.rep g).symm.toLinearMap)

theorem square_forward {ψ : G → ℂ} (h : ∀ i, PolarOrbit.Central C y (p.rep i) →
    ψ i = χ (g⁻¹*i*g)) (r : SquareCondition p x χ) : SquareCondition p y ψ := by
  intro q hq l hl
  have he : (p.rep g).symm.conj y = x := by rw [← hg];exact (p.rep g).conj.symm_apply_apply _
  have ha : (p.rep g).symm ∈ C.complexK := C.complexK.inv_mem (p.compact g)
  have h' := r _ (conjugate_central ha he hq) _ (curve_back hg hl)
  rw [tr_forward ha he hq] at h'
  simpa only [fun z ↦ h (l z) (hl.central z)] using h'

end Levi

end BMSZ.Cayley
