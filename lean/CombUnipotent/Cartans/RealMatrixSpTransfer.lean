import CombUnipotent.Cartans.RealMatrixSpMatch

/-! # Intertwiners between two actual Cartan subgroups in their respective charts -/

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

variable {t' s' r' : ℕ} {A' : Type} [Fintype A'] {B' : Chart t' s' r' A'}
  {H' : Subgroup (V ≃ₗ[ℂ] V)} {f : V ≃ₗ[ℂ] V} (q : Position C H' B')

def through (f : V ≃ₗ[ℂ] V) := p.P.map.symm.trans (f.trans q.P.map)

theorem through_map (f : V ≃ₗ[ℂ] V) (x : V) :
    p.through q f (p.P.map x) = q.P.map (f x) := by
  simp [through]

theorem moves (h : Sends C f H H') :
    across (p.through q f) (Change.torus t s r A) (Change.torus t' s' r' A') := by
  constructor
  · intro z hz
    obtain ⟨g,hg,he⟩ := p.back ⟨z,hz⟩
    obtain ⟨k,hk,hf⟩ := h.forward g hg
    obtain ⟨w,hm⟩ := q.forward k hk
    refine ⟨w.val,w.property,fun y ↦ ?_⟩
    obtain ⟨x,rfl⟩ := p.P.map.surjective y
    change ∀ x, p.P.map (g x) = scales z (p.P.map x) at he
    rw [← he,through_map,through_map,hf,hm]
  · intro w hw
    obtain ⟨k,hk,hm⟩ := q.back ⟨w,hw⟩
    obtain ⟨g,hg,hf⟩ := h.back k hk
    obtain ⟨z,he⟩ := p.forward g hg
    refine ⟨z.val,z.property,fun y ↦ ?_⟩
    obtain ⟨x,rfl⟩ := p.P.map.surjective y
    change ∀ x, q.P.map (k x) = scales w (q.P.map x) at hm
    rw [← he,through_map,through_map,hf,hm]

theorem through_real (h : f ∈ C.realGroup) :
    RealMap B.data B'.data (p.through q f) := by
  have hb : ∀ x y, C.B (f x) (f y) = C.B x y := h.1
  have hj : ∀ x, C.J (f x) = f (C.J x) := h.2
  refine ⟨p.hd.symm.trans q.hd,?_,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := p.P.map.surjective x
    obtain ⟨v,rfl⟩ := p.P.map.surjective y
    change B'.space.B _ _ = B.space.B _ _
    rw [through_map,through_map,q.P.B,p.P.B,hb]
  · intro y
    obtain ⟨x,rfl⟩ := p.P.map.surjective y
    change p.through q f (B.space.J (p.P.map x)) = B'.space.J _
    rw [← p.P.J,through_map,through_map,← q.P.J,hj]

theorem lines (h : Sends C f H H') :
    ∃ e c, lineMap (p.through q f) e c :=
  match_lines _ (separate _ _ _ _) (separate _ _ _ _) (p.moves q h)

end Position

end BMSZ.Counting.RealMatrix.Standard
