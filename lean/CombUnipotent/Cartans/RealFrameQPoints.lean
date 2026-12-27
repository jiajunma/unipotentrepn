import CombUnipotent.Cartans.RealFrameQRepresentatives

/-! # Representing every point of each row by an actual quaternionic character family -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module RealMatrix Regular Standard
open Cartans Diagonal
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q n t s r u : ℕ}
  {U U' : Subgroup (V ≃ₗ[ℂ] V)} {G : Type} [Fintype G]

open Langlands

namespace CShape
variable (x : CShape u G p q) (d : InC C p q)

def parameter (z : (actual d x).line.Points) : x.Common C :=
  Marked.representative _ (MonoidHom.id _) (x.point d) z

theorem classify (y : x.Common C) :
    ∃! z, (x.parameter d z).Related y 1 :=
  Marked.classify (actual d x) (MonoidHom.id _) (x.point d) (x.fixed d) (x.exhaustive d y)

theorem action (a b : (actual d x).line.Points) (w : CartanSp.Cross (Letters u) G) :
    (x.parameter d a).Related (x.parameter d b) w ↔ (actual d x).line.move w a = b :=
  Marked.moved (actual d x) (MonoidHom.id _) (x.point d) (x.fixed d) a b w

end CShape

namespace DShape
variable (x : DShape u G) (d : InD C (2*u+Fintype.card G))

def parameter (z : (actual d x).line.Points) : x.Common C :=
  Marked.representative _ (Wreath.joint _ _).subtype (x.point d) z

theorem preferred_parameter (z : (actual d x).line.Points) : (x.parameter d z).preferred :=
  ((x.point d).oriented_iff z.out.val (x.preferred d)).mpr z.out.property

theorem classify (y : x.Common C) (h : y.preferred) :
    ∃! z, (x.parameter d z).Related y 1 :=
  Marked.classify (actual d x) (Wreath.joint _ _).subtype (x.point d) (x.fixed d)
    (x.exhaustive d y h)

theorem action (a b : (actual d x).line.Points) (w : Wreath.joint (Letters u) G) :
    (x.parameter d a).Related (x.parameter d b) w.val ↔ (actual d x).line.move w a = b :=
  Marked.moved (actual d x) (Wreath.joint _ _).subtype (x.point d) (x.fixed d) a b w

end DShape

end BMSZ.Counting.CartanQ
