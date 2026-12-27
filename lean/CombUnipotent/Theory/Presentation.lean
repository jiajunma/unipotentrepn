import CombUnipotent.Theory.Exhaust
import CombUnipotent.Analysis.IntegralTenAll
import CombUnipotent.Unitary.Whittaker

/-! # Comparing the smooth model in §10 with the representations in the packet -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

variable {S : Stage} {H : Type} [Group H]

/-- A change of group coordinates and a topological intertwiner. Neither
irreducibility nor unitarity is part of this identification. -/
structure Presentation (X : Smooth S) (Y : Action H) where
  group : S.G ≃* H
  e : X.E ≃L[ℂ] Y.V
  comm : ∀ g v, e (X.π g v) = Y.act (group g) (e v)

namespace Presentation

variable {X : Smooth S} {Y : Action H} (i : Presentation X Y)

theorem inverse (g : S.G) (v : Y.V) :
    i.e.symm (Y.act (i.group g) v) = X.π g (i.e.symm v) := by
  apply i.e.injective
  rw [i.e.apply_symm_apply,i.comm,i.e.apply_symm_apply]

include i in
theorem simple (hn : Nontrivial X.E)
    (hs : Analysis.Positive.Irreducible (fun g ↦ (X.π g).toLinearMap)) : Y.Simple := by
  refine ⟨i.e.injective.nontrivial,?_⟩
  intro W hc hw
  let P := W.comap i.e.toLinearEquiv.toLinearMap
  have hp : IsClosed (P : Set X.E) := hc.preimage i.e.continuous
  have ha (g : S.G) (x : X.E) (hx : x ∈ P) : X.π g x ∈ P := by
    change i.e (X.π g x) ∈ W
    rw [i.comm]
    exact hw _ _ hx
  rcases hs P hp ha with h|h
  · left
    apply (Submodule.eq_bot_iff W).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := i.e.surjective y
    rw [(Submodule.eq_bot_iff P).mp h x hy,map_zero]
  · right
    apply Submodule.eq_top_iff'.mpr
    intro y
    obtain ⟨x,rfl⟩ := i.e.surjective y
    exact Submodule.eq_top_iff'.mp h x

/-- §6 is conjugate linear in the first variable. The packet convention
is linear there, so the arguments must be reversed. -/
def hermitian {B : Analysis.Positive.Form X.E} (h : UnitaryForm (fun g ↦ X.π g) B) :
    Hermitian Y.V where
  B x y := B (i.e.symm y) (i.e.symm x)
  add x y z := by rw [map_add,map_add]
  smul a x y := by rw [map_smul,map_smul,smul_eq_mul]
  herm x y := h.hermitian _ _

include i in
theorem unitary {B : Analysis.Positive.Form X.E} (h : UnitaryForm (fun g ↦ X.π g) B) :
    UnitaryLift.Unitarizable Y := by
  refine ⟨i.hermitian h,?_,?_,?_⟩
  · exact h.continuous.comp ((i.e.symm.continuous.comp continuous_snd).prodMk
      (i.e.symm.continuous.comp continuous_fst))
  · intro v _ hv
    rw [one_mul]
    exact h.positive _ (fun he ↦ hv (i.e.symm.injective (he.trans (map_zero _).symm)))
  · intro g x y
    obtain ⟨g,rfl⟩ := i.group.surjective g
    change B (i.e.symm (Y.act (i.group g) y)) (i.e.symm (Y.act (i.group g) x)) = _
    rw [i.inverse,i.inverse]
    exact h.invariant _ _ _

include i in
theorem conclusion (r : Result X) : Y.Simple ∧ UnitaryLift.Unitarizable Y := by
  obtain ⟨b⟩ := r.unitary
  exact ⟨i.simple r.nonzero r.simple,i.unitary b.form⟩

end Presentation

end BMSZ.Theory
