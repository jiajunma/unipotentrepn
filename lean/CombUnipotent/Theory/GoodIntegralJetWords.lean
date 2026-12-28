import CombUnipotent.Theory.GoodIntegralJetMatched

/-! # The order of a derivative word from its scalar action -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical

namespace Directional

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W]
open Derivative

variable {G H E F : Type*} [Group G] [Group H] [TopologicalSpace H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} (M : Induction.Model H H F W χ ρ)

namespace VectorDerivatives
variable {M} (h : VectorDerivatives M)

def word : List (Axis H) → W →L[ℂ] W
  | [] => .id ℂ W
  | d :: ds => (h.D d).comp (word ds)

theorem word_matched (hw : InfinitesimalAction M.L) (ev : H → F →L[ℂ] ℂ)
    (he : ∀ y f, ev y f = M.value f y) (ds : List (Axis H)) :
    ∃ A : F →L[ℂ] F, Order (generators M.L {d | Direction d}) ds.length A ∧
      Matched M A (h.word ds) := by
  induction ds with
  | nil => exact ⟨.id ℂ F,.id 0,⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩⟩
  | cons d ds ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨A,hA,ha⟩ := h.matched hw ev he d
    exact ⟨A.comp B,.step hA hB,ha.comp hb⟩

end VectorDerivatives

/-- A compact family of probes for vector sections. It only specifies
which compact set, derivative word and coefficient seminorm to use. -/
structure Probe (X : Type*) [TopologicalSpace X] where
  base : X → H
  continuous : Continuous base
  values : ∀ w : W, Continuous (fun x ↦ M.fib.ev (base x) w)
  directions : List (Axis H)
  p : Seminorm ℂ E
  hp : Continuous p

namespace Probe
variable {M} {X : Type*} [TopologicalSpace X] (p : Probe M X) (h : VectorDerivatives M)

def norm : Seminorm ℂ W :=
  ⨆ x, p.p.comp ((M.fib.ev (p.base x)).comp (h.word p.directions)).toLinearMap

theorem realize (hw : InfinitesimalAction M.L) (ev : H → F →L[ℂ] ℂ)
    (he : ∀ y f, ev y f = M.value f y) :
    ∃ J : MatrixTest M X Unit, J.base = p.base ∧ J.test = p.norm h ∧
      Order (generators M.L {d | Direction d}) p.directions.length J.L := by
  obtain ⟨A,hA,ha⟩ := h.word_matched hw ev he p.directions
  exact ⟨⟨p.base,p.values,p.p,p.hp,A,h.word p.directions,ha,fun _ _ ↦ ()⟩,rfl,rfl,hA⟩

end Probe
end Directional

end BMSZ.Theory.GoodIntegral
