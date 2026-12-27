import CombUnipotent.Cartans.RealMatrixSpChart

/-! # Reading the full diagonal coordinates on the original subgroup -/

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

def read (g : H) : RealTorus.Diagonal t s r A := (p.forward g.val g.property).choose

theorem formula (g : H) (x : V) :
    p.P.map (g.val x) = scales (p.read g).val (p.P.map x) :=
  (p.forward g.val g.property).choose_spec x

theorem unique {g : H} {z : RealTorus.Diagonal t s r A}
    (hg : ∀ x, p.P.map (g.val x) = scales z.val (p.P.map x)) : p.read g = z := by
  apply Subtype.ext
  obtain ⟨x,hx⟩ := p.P.map.surjective 1
  have he := (p.formula g x).symm.trans (hg x)
  funext i
  simpa only [hx,scales,Pi.one_apply,one_mul] using congrFun he i

def torus : H ≃* RealTorus.Diagonal t s r A := by
  have hi : Function.Injective p.read := by
    intro g h he
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    apply p.P.map.injective
    rw [p.formula,p.formula,he]
  have hs : Function.Surjective p.read := by
    intro z
    obtain ⟨g,hg,he⟩ := p.back z
    exact ⟨⟨g,hg⟩,p.unique he⟩
  refine { Equiv.ofBijective p.read ⟨hi,hs⟩ with map_mul' := ?_ }
  intro g h
  apply p.unique
  intro x
  change p.P.map (g.val (h.val x)) = scales ((p.read g).val * (p.read h).val) (p.P.map x)
  rw [p.formula,p.formula]
  funext i
  simp only [scales,Pi.mul_apply]
  ring

theorem torus_apply (g : H) (x : V) :
    p.P.map (g.val x) = scales (p.torus g).val (p.P.map x) := p.formula g x

theorem member (g : V ≃ₗ[ℂ] V) :
    g ∈ H ↔ ∃ z : RealTorus.Diagonal t s r A, ∀ x, p.P.transfer g x = scales z.val x := by
  constructor
  · intro h
    refine ⟨p.torus ⟨g,h⟩,fun y ↦ ?_⟩
    obtain ⟨x,rfl⟩ := p.P.map.surjective y
    rw [p.P.transfer_map]
    exact p.torus_apply ⟨g,h⟩ x
  · rintro ⟨z,hz⟩
    obtain ⟨f,hf,hh⟩ := p.back z
    have heq : g = f := by
      apply LinearEquiv.ext
      intro x
      apply p.P.map.injective
      rw [← p.P.transfer_map,hz,hh]
    rwa [heq]

end Position

end BMSZ.Counting.RealMatrix.Standard
