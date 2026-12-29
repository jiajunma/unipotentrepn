import CombUnipotent.Theory.GoodTowerAtlas
import CombUnipotent.Theory.InducedUnitaryTensor

/-! # The oscillator and source on a diagonal product -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (CompletedTensor pureTensor)
open InducedUnitary

variable {G H : Type} [Group G] [Group H]

/-- The action of the first group is on the oscillator. The second acts
diagonally by the actual source and oscillator representations. -/
abbrev diagonal (X : Action H) (W : Action (G × H)) : Action (G × H) where
  V := CompletedTensor X.V W.V
  tadd := (tensor X W).tadd
  tsmul := (tensor X W).tsmul
  hausdorff := (tensor X W).hausdorff
  act := (tensor X W).act.comp ((MonoidHom.snd G H).prod (MonoidHom.id _))
  cont _ := (tensor X W).cont _

theorem pure (X : Action H) (W : Action (G × H)) (g : G) (h : H) (v : X.V) (y : W.V) :
    (diagonal X W).act (g,h) (pureTensor v y) =
      pureTensor (X.act h v) (W.act (g,h) y) :=
  tensor_pure (h,(g,h)) v y

/-- The tensor in the fixed tower is specified independently of the
partition, the row, and the analytic Schrödinger polarization. -/
structure Tensors (T : Tower) where
  W : ∀ s z w, Action (T.G s z × T.G s.dual w)
  actual : ∀ s z w, T.pair s z w → ∀ a ∈ T.cw s.dual w,
    Nonempty (Action.Match (diagonal (T.rep s.dual w a) (W s z w)) (T.tensor s z w a))

end BMSZ.Theory.GoodTower
