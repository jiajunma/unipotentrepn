import CombUnipotent.Howe.IterateAll

/-!
# The pairing before and after a compact average

In either direction the finite interpolation problem takes place
in the original source. For the reverse direction the functional
must vanish on the kernel of the original map.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary MeasureTheory QuotientDual
open scoped Classical
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace Contragredient

variable {A : ClassicalGroup} {d : A.CoverData} {X Y U V : Action A.G}
  {J : Pairing X.V U.V} {B : Pairing Y.V V.V}
  (a : Contragredient d (operators X) (operators U) J)
  (b : Contragredient d (operators Y) (operators V) B)
  (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f)

theorem dual_separates {u v : U.V} (h : ∀ x, J x u = J x v)
    (a : Contragredient d (operators X) (operators U) J) : u = v := by
  apply sub_eq_zero.mp
  exact a.pairing.right _ (fun x ↦ by rw [map_sub,h,sub_self])

include a b hf

theorem compact_match {κ : A.native.K → ℂ}
    (u : U.V) (v : V.V) (l : U.V) (r : V.V)
    (hl : ∀ L : U.V →L[ℂ] ℂ, L l = ∫ k, κ k * L (U.act k.val u) ∂A.dk)
    (hr : ∀ L : V.V →L[ℂ] ℂ, L r = ∫ k, κ k * L (V.act k.val v) ∂A.dk)
    (S : Submodule ℂ X.V)
    (hS : ∀ x, ∃ y ∈ S, ∀ L : X.V →L[ℂ] ℂ,
      L y = ∫ k, κ k * L (X.act k.val⁻¹ x) ∂A.dk)
    (h : ∀ x ∈ S, J x u = B (f x) v) : ∀ x, J x l = B (f x) r := by
  intro x
  obtain ⟨y,hy,he⟩ := hS x
  let L : U.V →L[ℂ] ℂ := ⟨J x,a.pairing.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let M : V.V →L[ℂ] ℂ := ⟨B (f x),b.pairing.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let P : X.V →L[ℂ] ℂ := ⟨J.flip u,a.pairing.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let Q : Y.V →L[ℂ] ℂ := ⟨B.flip v,b.pairing.continuous.comp (continuous_id.prodMk continuous_const)⟩
  change L l = M r
  rw [hl,hr]
  change (∫ k, κ k * J x (operators U k.val u) ∂A.dk) =
    ∫ k, κ k * B (f x) (operators V k.val v) ∂A.dk
  simp_rw [a.pairing.adjoint,b.pairing.adjoint]
  have ht (k : A.native.K) : operators Y k.val⁻¹ (f x) = f (X.act k.val⁻¹ x) := (hf _ _).symm
  simp_rw [ht]
  exact (he P).symm.trans ((h y hy).trans (he (Q.comp f)))

theorem finite_transpose {v : V.V} (hv : FiniteOrbit A.native.K.subtype (operators V) v) :
    ∃ u, ∀ x, J x u = B (f x) v := by
  obtain ⟨κ,hκ,hk,h⟩ := finite_reproduced A.dk A.native.K.subtype (operators V) v
    ((b.right.strong _).comp continuous_subtypeVal) hv
  obtain ⟨S,hS,hs⟩ := a.left.admissible κ hκ hk
  obtain ⟨u,hu⟩ := a.pairing.interpolate S ((B.flip v).comp f.toLinearMap)
  obtain ⟨l,hl⟩ := a.right.toSmoothModerate.compact_forward κ hκ u
  exact ⟨l,compact_match a b f hf (κ := κ) u v l v hl h S hs hu⟩

theorem finite_range {u : U.V} (hi : ∀ x, f x = 0 → J x u = 0)
    (hu : FiniteOrbit A.native.K.subtype (operators U) u) :
    ∃ v, ∀ x, J x u = B (f x) v := by
  obtain ⟨κ,hκ,hk,h⟩ := finite_reproduced A.dk A.native.K.subtype (operators U) u
    ((a.right.strong _).comp continuous_subtypeVal) hu
  obtain ⟨S,hS,hs⟩ := a.left.admissible κ hκ hk
  have m : J.flip u ∈ LinearMap.range f.toLinearMap.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    exact (Submodule.mem_dualAnnihilator _).mpr hi
  obtain ⟨g,hg⟩ := m
  obtain ⟨v,hv⟩ := b.pairing.interpolate (S.map f.toLinearMap) g
  obtain ⟨r,hr⟩ := b.right.toSmoothModerate.compact_forward κ hκ v
  refine ⟨r,compact_match a b f hf (κ := κ) u v u r h hr S hs ?_⟩
  intro x hx
  exact (DFunLike.congr_fun hg x).symm.trans (hv (f x) ⟨x,hx,rfl⟩).symm

theorem finite_preimage (hi : Function.Injective f) {u : U.V}
    (hu : FiniteOrbit A.native.K.subtype (operators U) u) :
    ∃ v, ∀ x, J x u = B (f x) v := by
  refine finite_range a b f hf (fun x hx ↦ ?_) hu
  rw [(map_eq_zero_iff _ hi).mp hx,map_zero,LinearMap.zero_apply]

end Contragredient
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
