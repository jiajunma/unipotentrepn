import CombUnipotent.Cartans.RealParameterDPeriods

/-! # Full type D character families and the ordered Cartan parameters -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
open CartanB.Langlands (Axis N)
open CartanB (unitSign Directions lattice Split Frame)
variable {t s r n : ℕ} {A B G : Type} [Fintype A]
  {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

/-- A signed identification together with every translated character.
Its parity specifies the orientation of the identification. -/
structure Parameter (e : B ⊕ G ≃ Merged t s r A) (o : Axis t s r A ≃ Fin n) where
  chart : SignedPerm (Merged t s r A)
  family : Gamma (ξ e chart) (base e o chart)

def toLocal (x : Parameter e o) : CartanSp.Parameter false e :=
  ⟨x.chart,x.family.split,(admissible e o _).mp x.family.admissible⟩

def ofLocal (o : Axis t s r A ≃ Fin n) (x : CartanSp.Parameter false e) : Parameter e o :=
  ⟨x.chart,(Gamma.components _ ((admissible e o x.chart).mpr x.valid)).symm x.component⟩

theorem ofLocal_toLocal (x : Parameter e o) : ofLocal o (toLocal x) = x := by
  obtain ⟨q,γ⟩ := x
  exact congrArg (Parameter.mk q)
    ((Gamma.components (ξ e q) γ.admissible).symm_apply_apply γ)

theorem toLocal_ofLocal (o : Axis t s r A ≃ Fin n) (x : CartanSp.Parameter false e) :
    toLocal (ofLocal o x) = x := by
  refine CartanSp.Parameter.ext rfl ?_
  exact (Gamma.components (ξ e x.chart)
    ((admissible e o x.chart).mpr x.valid)).apply_symm_apply x.component

def identify (e : B ⊕ G ≃ Merged t s r A) (o : Axis t s r A ≃ Fin n) :
    Parameter e o ≃ CartanSp.Parameter false e where
  toFun := toLocal
  invFun := ofLocal o
  left_inv := ofLocal_toLocal
  right_inv := toLocal_ofLocal o

def rawEquiv (e : B ⊕ G ≃ Merged t s r A) :
    Packet s r e ≃ CartanSp.ParameterFrame false e where
  toFun := Packet.raw
  invFun := Packet.mk
  left_inv _ := rfl
  right_inv _ := rfl

def realize (e : B ⊕ G ≃ Merged t s r A) (o : Axis t s r A ≃ Fin n) :
    Packet s r e ≃ Parameter e o :=
  (rawEquiv e).trans ((CartanSp.ParameterFrame.localEquiv false e).trans (identify e o).symm)

theorem realize_chart (o : Axis t s r A ≃ Fin n) (v : Packet s r e) :
    (realize e o v).chart = v.chart := rfl

theorem realize_split (o : Axis t s r A ≃ Fin n) (v : Packet s r e) :
    (realize e o v).family.split = Split.character v.raw.actual :=
  congrArg CartanSp.Parameter.component (toLocal_ofLocal o v.raw.extract)

end BMSZ.Counting.CartanD.Langlands
