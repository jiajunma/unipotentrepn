import CombUnipotent.Symmetric.MarkedLinearTransport
import CombUnipotent.Symmetric.MarkedUnitaryTransport
import CombUnipotent.Symmetric.MarkedRelabel

/-! # Geometric transport on the two ordinary diagonal groups -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Frame Standard

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {B C : Basis (Fin n) ℂ V} {x y : Marked n} {σ : S n}

theorem LinearFrame.conjugate {q : Bool} {X : LinearData q V}
    (hb : x.LinearFrame X B) (hc : y.LinearFrame X C) {g : X.group}
    (hg : Carries B C σ g.val) (hp : x.Matches y σ) (z : x.torus false) :
    g * (hb.linearEquiv z).val * g⁻¹ = (hc.linearEquiv (hp.relabel false z)).val :=
  Subtype.ext (hg.conjugate_diag z.val)

theorem UnitaryFrame.conjugate {X : UnitaryData V}
    (hb : x.UnitaryFrame X B) (hc : y.UnitaryFrame X C) {g : X.group}
    (hg : Carries B C σ g.val) (hp : x.Matches y σ) (z : x.torus true) :
    g * (hb.unitaryEquiv z).val * g⁻¹ = (hc.unitaryEquiv (hp.relabel true z)).val :=
  Subtype.ext (hg.conjugate_diag z.val)

end BMSZ.Counting.Symmetric.Marked
