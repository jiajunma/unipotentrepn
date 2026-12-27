import CombUnipotent.Cartans.RealMatrixCartanTransport

/-! # Recognizing the full-rank Cartan centralizers inside a fixed classical space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Change
variable {C : ClassicalSpace V} {H : Subgroup (V ≃ₗ[ℂ] V)}

/-- Centralizer of a full-rank, theta-stable, real abelian algebra.
The relation to a chosen real-group definition of Cartan subgroups is external. -/
inductive IsCartan (C : ClassicalSpace V) [FiniteDimensional ℂ V] :
    Subgroup (V ≃ₗ[ℂ] V) → Prop where
  | fromLie {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (F : Toral C U) (hi : Function.Injective F.op) (hr : finrank ℂ V / 2 ≤ finrank ℝ U) :
      IsCartan C (centralizer C (Set.range F.op))

variable {I U : Type} [Fintype I] [DecidableEq I] [AddCommGroup U] [Module ℝ U]
  [FiniteDimensional ℝ U] {D : FormData I} {T : Set (FormData.Vec I)}

theorem Diagonal.of_realization (F : Diagonal D U)
    (hr : finrank ℂ (FormData.Vec I) / 2 ≤ finrank ℝ U)
    (hm : maximal D T) (h : realizes C H D T) : IsCartan C H := by
  obtain ⟨P,hf,hr'⟩ := h
  have he : H = centralizer C (Set.range (P.pull F.family).op) := by
    apply Subgroup.ext
    intro g
    rw [P.centralizer_iff]
    change g ∈ H ↔ P.transfer g ∈ centralizer D.space (Set.range F.op)
    rw [F.member hr hm]
    constructor
    · intro hg
      obtain ⟨z,hz,he⟩ := hf _ hg
      refine ⟨z,hz,fun y ↦ ?_⟩
      obtain ⟨x,rfl⟩ := P.map.surjective y
      rw [P.transfer_map,he]
    · rintro ⟨z,hz,he⟩
      obtain ⟨f,hf,hh⟩ := hr' z hz
      have heq : g = f := by
        apply LinearEquiv.ext
        intro x
        apply P.map.injective
        rw [← P.transfer_map,he,hh]
      rwa [heq]
  rw [he]
  refine .fromLie (P.pull F.family) (P.pull_injective (F := F.family) F.injective) ?_
  rw [P.map.finrank_eq]
  exact hr

theorem Diagonal.exists_realization (F : Diagonal D U)
    (hr : finrank ℂ (FormData.Vec I) / 2 ≤ finrank ℝ U)
    (hm : maximal D T) (he : C.ε = 1) (hd : C.d = 1)
    (hs : C.gradingSignature = D.space.gradingSignature) :
    ∃ H, IsCartan C H ∧ realizes C H D T := by
  obtain ⟨P⟩ := RealBasis.isometry he hd (D := D.space) rfl rfl hs
  have hz := P.realize F.family (F.realization hr hm)
  exact ⟨_,F.of_realization hr hm hz,hz⟩

end BMSZ.Counting.RealMatrix.Regular
