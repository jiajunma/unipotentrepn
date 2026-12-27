import CombUnipotent.Cartans.RealParameterSpConjugator
import CombUnipotent.Cartans.SpTranslation

/-! # All symplectic and genuine parameters on a Cartan of the specified shape -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB Sum RealTorus
variable {t k : ℕ} {A B G : Type}

abbrev Axis (t k : ℕ) (A : Type) := Space (Fin t) A k
abbrev Roots (t k : ℕ) (A : Type) := CartanB.Langlands.ChoiceOfRoots t k 0 A

variable (m : Bool) (e : B ⊕ G ≃ Axis t k A) (d : Roots t k A)

def baseWeight (q : SignedPerm (Axis t k A)) :=
  Directions.twiceWeight (halfOf m e q) (unitSign q) 0 + delta (d q)

variable [Fintype A]

theorem periods (w : Axis t k A → ℤ) :
    Periodic (w - Meta.correction m) ↔ Periods m w := by
  rw [periodic_iff,generator_periods]
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa [circleWeight,Meta.correction] using h (inl i),
      fun j ↦ h (inr (inl j))⟩
  · rintro ⟨hp,hc⟩ (i|(j|u))
    · simpa [circleWeight,Meta.correction] using hp i
    · exact hc j
    · exact Fin.elim0 u

theorem admissible (q : SignedPerm (Axis t k A)) :
    Periodic (baseWeight m e d q - Meta.correction m) ↔ Admissible m (halfOf m e q) :=
  (periods m _).trans (halfOf_periods m e q (d q) 0)

structure Param (m : Bool) (e : B ⊕ G ≃ Axis t k A) (d : Roots t k A) where
  chart : SignedPerm (Axis t k A)
  family : Meta.Family m (lattice e chart) (baseWeight m e d chart)

def index (q : SignedPerm (Axis t k A)) (hq : Admissible m (halfOf m e q)) :
    Meta.Family m (lattice e q) (baseWeight m e d q) ≃ Components m A :=
  (Meta.Family.normalize _ _ _).trans
    ((Gamma.components _ ((admissible m e d q).mpr hq)).trans (componentEquiv m A))

variable {m e d}

theorem Param.valid (x : Param m e d) : Admissible m (halfOf m e x.chart) :=
  (admissible m e d x.chart).mp x.family.ordinary.admissible

def toLocal (x : Param m e d) : Parameter m e :=
  ⟨x.chart,index m e d _ x.valid x.family,x.valid⟩

def ofLocal (d : Roots t k A) (x : Parameter m e) : Param m e d :=
  ⟨x.chart,(index m e d x.chart x.valid).symm x.component⟩

def identify (m : Bool) (e : B ⊕ G ≃ Axis t k A) (d : Roots t k A) :
    Param m e d ≃ Parameter m e where
  toFun := toLocal
  invFun := ofLocal d
  left_inv x := by
    obtain ⟨q,f⟩ := x
    exact congrArg (Param.mk q) ((index m e d q (Param.valid ⟨q,f⟩)).symm_apply_apply f)
  right_inv x := Parameter.ext rfl ((index m e d x.chart x.valid).apply_symm_apply x.component)

def realize (m : Bool) (e : B ⊕ G ≃ Axis t k A) (d : Roots t k A) :
    ParameterFrame m e ≃ Param m e d :=
  (ParameterFrame.localEquiv m e).trans (identify m e d).symm

theorem realize_chart (d : Roots t k A) (v : ParameterFrame m e) :
    (realize m e d v).chart = v.chart := rfl

theorem realize_split (d : Roots t k A) (v : ParameterFrame m e) :
    (realize m e d v).family.ordinary.split = Split.character v.actual :=
  (componentEquiv m A).injective (congrArg Parameter.component
    ((identify m e d).apply_symm_apply v.extract))

end BMSZ.Counting.CartanSp.Langlands
