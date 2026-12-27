import CombUnipotent.Cartans.RealMatrixBPlace

/-! # The two transporter matrices of an odd orthogonal chart -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeBModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum
open CartanB.Langlands
open CartanB (realIncl IntegralWeyl)
attribute [local instance] oddDecidable
variable {t s r n : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K : Subgroup (V ≃ₗ[ℂ] V)} {pos : Bool}

variable (a : Place C H t s r A pos) (b : Place C K t s r A pos) {f : V ≃ₗ[ℂ] V}

omit [DecidableEq A] in
theorem through_real (hf : f ∈ C.realGroup) :
    a.through b f ∈ (odd t s r A pos).space.realGroup := by
  have hb : ∀ x y, C.B (f x) (f y) = C.B x y := hf.1
  have hj : ∀ x, C.J (f x) = f (C.J x) := hf.2
  constructor
  · intro x y
    obtain ⟨u,rfl⟩ := a.P.map.surjective x
    obtain ⟨v,rfl⟩ := a.P.map.surjective y
    rw [Position.through_map,Position.through_map,b.P.B,a.P.B,hb]
  · intro y
    obtain ⟨u,rfl⟩ := a.P.map.surjective y
    rw [← a.P.J,Position.through_map,Position.through_map,← b.P.J,hj]

theorem through_normalizes (hf : Sends C f H K) :
    normalizes (matrixOf (a.through b f)) :=
  (across_iff _).mp (a.moves b hf)

theorem realize_matrix {M : Odd (LinesOf t s r A)}
    (ho : special (if pos then 1 else -1) M) (hn : normalizes M) :
    ∃ f : V ≃ₗ[ℂ] V, Sends C f H K ∧ matrixOf (a.through b f) = M := by
  obtain ⟨hd,hg⟩ := (odd_group pos M).mp ho
  let g := FormData.action M hd
  let f := a.P.map.trans (g.trans b.P.map.symm)
  have hfg (x : V) : b.P.map (f x) = g (a.P.map x) := b.P.map.apply_symm_apply _
  have he : a.through b f = g := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := a.P.map.surjective y
    rw [Position.through_map,hfg]
  have hm : matrixOf (a.through b f) = M := by rw [he]; exact matrixOf_action M hd
  refine ⟨f,a.sends b ?_ ((across_iff _).mpr (by rw [hm]; exact hn)),hm⟩
  have hb := hg.1
  have hj := hg.2
  refine ⟨fun x y ↦ ?_,fun x ↦ b.P.map.injective ?_⟩
  · rw [← b.P.B,hfg,hfg,hb,a.P.B]
  · rw [b.P.J,hfg,hfg,a.P.J,hj]

end BMSZ.Counting.RealMatrix.TypeBModel
