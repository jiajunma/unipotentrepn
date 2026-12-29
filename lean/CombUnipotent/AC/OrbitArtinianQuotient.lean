import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.KrullDimension.Basic

/-! # Finite length from a radical support condition over a local ring
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {A M : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]

theorem quotient_artinian (I : Ideal A)
    (h : IsLocalRing.maximalIdeal A ≤ I.radical) : IsArtinianRing (A ⧸ I) := by
  apply isArtinianRing_iff_krullDimLE_zero.mpr
  apply Ring.krullDimLE_zero_iff.mpr
  intro J hj
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hi : I ≤ J.comap f := by
    intro a ha
    change Ideal.Quotient.mk I a ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact J.zero_mem
  have hp : (J.comap f).IsPrime := hj.comap f
  have he : J.comap f = IsLocalRing.maximalIdeal A :=
    le_antisymm (IsLocalRing.le_maximalIdeal hp.ne_top)
      (h.trans (hp.radical_le_iff.mpr hi))
  have hm : (J.comap f).IsMaximal := he.symm ▸ IsLocalRing.maximalIdeal.isMaximal A
  have d := Ideal.map_eq_top_or_isMaximal_of_surjective f hf hm
  rw [Ideal.map_comap_of_surjective f hf] at d
  exact d.resolve_left hj.ne_top

theorem finite_local (h : IsLocalRing.maximalIdeal A ≤ (Module.annihilator A M).radical) :
    IsFiniteLength A M := by
  have ha := quotient_artinian _ h
  let ht := Module.isTorsionBySet_annihilator A M
  let := ht.module
  have : Module.Finite (A ⧸ Module.annihilator A M) M :=
    Module.Finite.of_restrictScalars_finite A _ _
  apply isFiniteLength_iff_isNoetherian_isArtinian.mpr
  refine ⟨inferInstance, ?_⟩
  exact (ht.semilinearMap.isArtinian_iff_of_bijective Function.bijective_id).mpr inferInstance

end BMSZ.AC.Orbit
