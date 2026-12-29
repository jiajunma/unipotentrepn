import CombUnipotent.CountingProof.DualFormRoot
import CombUnipotent.CountingProof.DualExistence
import CombUnipotent.CountingProof.DualLinear

/-! # The underlying classical space of a dual form

The auxiliary classical model has the very same form as the
given complex space. Its auxiliary real data are not conditions
on dual group elements. In particular the sign of the form is
specified even on a space of dimension zero.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V}

open ClassicalSpace

def isOrthogonal (f : Family) : Bool := decide (formKind f = .orthogonal)

structure ClassicalMatch (D : Model n f V) (C : ClassicalSpace V) : Prop where
  nonlinear : formKind f ≠ .linear
  form : C.B = D.B
  sign : C.ε = if isOrthogonal f then 1 else -1

theorem classical_realization (D : Model n f V) (h : formKind f ≠ .linear) :
    ∃ C : ClassicalSpace V, ClassicalMatch D C := by
  cases hk : formKind f with
  | linear => exact (h hk).elim
  | alternating =>
    have hd : finrank ℂ V = finrank ℂ (Coord n × Coord n) := by
      rw [D.size, alternating_dimension hk, finrank_prod, finrank_pi, Fintype.card_fin, two_mul]
    let C := (symplectic n).rebase (LinearEquiv.ofFinrankEq _ _ hd)
    obtain ⟨hb, hs⟩ := D.alternating hk
    have he : C.ε = -1 := rfl
    obtain ⟨C', hB, hε⟩ := realize_form C hb fun x y ↦ by
      rw [he, neg_one_mul]
      exact (hs.neg_eq x y).symm
    exact ⟨C', h, hB, by rw [hε, he]; simp [isOrthogonal, hk]⟩
  | orthogonal =>
    let d := finrank ℂ V
    have hd : finrank ℂ V = finrank ℂ (Coord d) := by rw [finrank_pi, Fintype.card_fin]
    let C := (compactOrthogonal d).rebase (LinearEquiv.ofFinrankEq _ _ hd)
    obtain ⟨hb, hs⟩ := D.orthogonal hk
    have he : C.ε = 1 := rfl
    obtain ⟨C', hB, hε⟩ := realize_form C hb fun x y ↦ by
      rw [he, one_mul]
      exact hs.eq y x
    exact ⟨C', h, hB, by rw [hε, he]; simp [isOrthogonal, hk]⟩

variable {C : ClassicalSpace V}

theorem ClassicalMatch.orthogonal_iff (h : ClassicalMatch D C) :
    C.ε = 1 ↔ formKind f = .orthogonal := by
  rw [h.sign]
  by_cases ho : formKind f = .orthogonal <;> simp [isOrthogonal, ho] <;> norm_num

theorem classical_lie_iff (h : ClassicalMatch D C) (X : Module.End ℂ V) :
    X ∈ lie D ↔ X ∈ C.g := by
  rw [mem_lie, ← h.form]
  change (∀ x y, C.B (X x) y = C.B x (-(X y))) ↔
    ∀ x y, C.B (X x) y + C.B x (X y) = 0
  simp only [map_neg, eq_neg_iff_add_eq_zero]

theorem classical_group_iff (h : ClassicalMatch D C) (g : V ≃ₗ[ℂ] V) :
    g ∈ linearGroup D ↔
      g ∈ C.isometryGroup ∧ (C.ε = 1 → LinearMap.det g.toLinearMap = 1) := by
  rw [linearGroup_classical D C h.form.symm, h.orthogonal_iff]
  apply and_congr_right'
  exact imp_congr_right fun _ ↦
    ⟨fun e ↦ by rw [← LinearEquiv.coe_det, e]; rfl, fun e ↦ Units.ext (by rw [LinearEquiv.coe_det, e]; rfl)⟩

end BMSZ.Counting.DualGroup
