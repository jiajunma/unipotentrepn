import CombUnipotent.AC.ReesIdentification
import CombUnipotent.AC.ReesInterchange
import CombUnipotent.AC.ReesAdditive
import CombUnipotent.AC.OrbitClosedClass

/-! # Equality of classes of the two actual saturated fibres
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

universe w

open Orbit

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    {D : ModuleCat.{0} A → Prop}
    (s t : End A M) (h : Commute s t)

/-- Reduce by the second parameter, divide by all power torsion for
the first, and reduce by that parameter on the resulting module. -/
def finalFibre : ModuleCat.{0} A :=
  ModuleCat.of A (((M ⧸ t.range) ⧸ torsion (onAxis s t h)) ⧸ (clean (onAxis s t h)).range)

theorem sup_le_denominator : s.range ⊔ t.range ≤ denominator s t := by
  apply sup_le_sup_left
  intro x hx
  apply (le_iSup (fun n : ℕ ↦ t.range.comap (s ^ n)) 0)
  simpa using hx

theorem fibre_member (hd : subquotients D) (hc : common s t D) :
    D (finalFibre s t h) := by
  obtain ⟨e⟩ := fibre_equiv s t h
  exact iso_member hd e.symm (interval_member hd (sup_le_denominator s t) le_top hc.1)

theorem common_symm (hc : common s t D) (he : Commute s t) : common t s D := by
  rw [common, sup_comm t.range, inf_comm t.range, ← he.eq]
  exact hc

theorem same_fibre_class [IsNoetherian A M] (hs : Function.Injective s)
    (ht : Function.Injective t) (hd : subquotients D) (hc : common s t D) :
    D (finalFibre s t h) ∧ D (finalFibre t s h.symm) ∧
    sameClass.{w} D (finalFibre s t h) (finalFibre t s h.symm) := by
  refine ⟨fibre_member s t h hd hc, fibre_member t s h.symm hd (common_symm s t hc h),?_⟩
  intro G _ v hv
  obtain ⟨e⟩ := fibre_equiv s t h
  obtain ⟨f⟩ := fibre_equiv t s h.symm
  have eq := (iterated_specialization (R := A) (M := M) inferInstance s t h hs ht G _
    (interval_reading s t hd hc hv)).2
  exact (iso_value hv.1 e).trans (eq.trans (iso_value hv.1 f).symm)

end BMSZ.AC.Rees
