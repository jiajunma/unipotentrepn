import CombUnipotent.Theory.MixedBoundFilteredGenerators
import CombUnipotent.Theory.GoodOscillatorUniversal

/-! # The actual complexification of the real enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]

open GoodOscillator
attribute [local instance 2000] LieRing.ofAssociativeRing
variable (L : Type) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

theorem complex_span :
    (Submodule.span ℂ (Set.range (inclusion L))).FG := by
  let U := (inclusion L).toLinearMap.range
  have h : U.FG := by
    change (inclusion L).toLinearMap.range.FG
    rw [← Submodule.map_top]
    exact (Module.Finite.fg_top (R := ℝ) (M := L)).map _
  obtain ⟨s,hs⟩ := h
  change (Submodule.span ℂ (U : Set (Envelope L))).FG
  rw [← hs,Submodule.span_span_of_tower]
  exact ⟨s,rfl⟩

def envelope : Filtered (Envelope L) :=
  of_generators (Set.range (inclusion L)) (complex_span L) (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨⁅x,y⁆,(LieHom.map_lie _ _ _).trans (LieRing.of_associative_ring_bracket _ _)⟩)
    (generators_span L)

theorem envelope_noetherian : IsNoetherianRing (Envelope L) :=
  noetherian (envelope L)

def transport {T : Type} [Ring T] [Algebra ℂ T] (B : Filtered T) (e : R ≃ₐ[ℂ] T) :
    Filtered R where
  V := B.V.map e.symm.toLinearMap
  fg := B.fg.map _
  unit := by
    rw [Submodule.one_eq_span,Submodule.span_singleton_le_iff_mem]
    exact ⟨1,B.unit (Submodule.mem_one.mpr ⟨1,map_one _⟩),map_one e.symm⟩
  commutator := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,B.commutator x hx y hy,by simp⟩
  span := by
    apply top_unique
    intro x _
    have hx : e x ∈ Algebra.adjoin ℂ (B.V : Set T) := by rw [B.span]; trivial
    rw [← e.symm_apply_apply x]
    generalize e x = y at hx ⊢
    induction hx using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin ⟨z,hz,rfl⟩
    | algebraMap c => rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb

end BMSZ.Theory.MixedBound
