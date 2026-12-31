import CombUnipotent.Theory.StandardSpan

/-! # The ambient coordinates of an actual packet label -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace CharacterSpace.Block

variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
    {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {xs : DualPart}
    {I : Type} {X : CharacterSpace (T.G s z)} {B : X.Block I}

namespace Within
variable (h : Within D C xs B)
    (A : GoodTower.Representatives (T.rep s z) (T.cw s z)) (a : C.Unip xs s z)

theorem coordinates {w : I →₀ ℂ} :
    B.expand w = X.trace (T.rep s z a.val) ↔ w = Finsupp.single (h.index A a) 1 := by
  have e : B.expand (Finsupp.single (h.index A a) 1) = X.trace (T.rep s z a.val) := by
    rw [B.single,one_smul]
    exact (trace_match h.registered h.closed (h.member _ a.property.irr.1) (B.member _)
      (h.identifies A a)).symm
  rw [← e]
  exact (B.injective h.registered).eq_iff

theorem index_iff (i : I) :
    h.index A a = i ↔ Nonempty (Action.Match (T.rep s z a.val) (B.π i)) := by
  constructor
  · intro e
    rw [← e]
    exact ⟨h.identifies A a⟩
  · intro m
    exact (h.entry a).unique ⟨h.identifies A a⟩ m

end Within
end CharacterSpace.Block

end BMSZ.Theory
