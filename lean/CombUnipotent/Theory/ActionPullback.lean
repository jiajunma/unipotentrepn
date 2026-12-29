import CombUnipotent.Theory.Continuous

/-! # Pulling a continuous linear action back along a group homomorphism -/

noncomputable section
namespace BMSZ.Theory.Langlands

variable {G H : Type} [Group G] [Group H]

def pull (f : G →* H) (X : Action H) : Action G where
  V := X.V
  act := X.act.comp f
  cont g := X.cont (f g)

end BMSZ.Theory.Langlands
