import CombUnipotent.Cartans.RealMatrixSpQuatImage

/-! # Real transport between two occurrences of the same Cartan chart -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

variable [Fintype A] {B : Chart t s r A}

namespace Position
variable (p : Position C H B)

variable {H' : Subgroup (V ≃ₗ[ℂ] V)} {f : V ≃ₗ[ℂ] V} (q : Position C H' B)

theorem sends (hf : f ∈ C.realGroup) (hc : across (p.through q f)
    (Change.torus t s r A) (Change.torus t s r A)) : Sends C f H H' := by
  refine ⟨hf,?_,?_⟩
  · intro g hg
    obtain ⟨z,he⟩ := p.forward g hg
    obtain ⟨w,hw,hm⟩ := hc.1 z.val z.property
    obtain ⟨k,hk,hk'⟩ := q.back ⟨w,hw⟩
    refine ⟨k,hk,fun x ↦ q.P.map.injective ?_⟩
    rw [← p.through_map q,he,hm,through_map,hk']
  · intro k hk
    obtain ⟨w,hk'⟩ := q.forward k hk
    obtain ⟨z,hz,hm⟩ := hc.2 w.val w.property
    obtain ⟨g,hg,he⟩ := p.back ⟨z,hz⟩
    change ∀ x, p.P.map (g x) = scales z (p.P.map x) at he
    refine ⟨g,hg,fun x ↦ q.P.map.injective ?_⟩
    rw [← p.through_map q,he,hm,through_map,hk']

def move (g : Isometry B.space B.space) :=
  p.P.trans (g.trans q.P.symm)

theorem move_real (g : Isometry B.space B.space) : (p.move q g).map ∈ C.realGroup :=
  ⟨(p.move q g).B,fun x ↦ ((p.move q g).J x).symm⟩

theorem through_move (g : Isometry B.space B.space) :
    p.through q (p.move q g).map = g.map := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := p.P.map.surjective x
  rw [through_map]
  exact q.P.map.apply_symm_apply _

theorem transport (h : H) (k : H') :
    (∀ x, f (h.val x) = k.val (f x)) ↔
    ∀ y, p.through q f (scales (p.torus h).val y) =
      scales (q.torus k).val (p.through q f y) := by
  constructor
  · intro hm y
    obtain ⟨x,rfl⟩ := p.P.map.surjective y
    rw [← p.torus_apply,through_map,through_map,hm,q.torus_apply]
  · intro hm x
    apply q.P.map.injective
    have he := hm (p.P.map x)
    rw [← p.torus_apply,through_map,through_map,← q.torus_apply] at he
    exact he

end Position

end BMSZ.Counting.RealMatrix.Standard
