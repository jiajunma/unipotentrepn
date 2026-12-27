import CombUnipotent.Cartans.RealParameterTwist
import CombUnipotent.Cartans.BParameters

/-! # Odd orthogonal character families and signed frames in Definition 4.2 -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t s r : ℕ} {A B G : Type}

/-- Transport a lattice weight from the source through ξ. -/
def lattice {I J : Type} (e : I ≃ J) (q : SignedPerm J) : (I → ℤ) →+ (J → ℤ) where
  toFun n i := (unitSign q i).val * n (e.symm (q.π.symm i))
  map_zero' := by ext; simp
  map_add' n m := by ext; simp [mul_add]

namespace Langlands

abbrev Axis (t s r : ℕ) (A : Type) := Axes (Fin t) A (Fin s) (Fin r)
abbrev ChoiceOfRoots (t s r : ℕ) (A : Type) :=
  SignedPerm (Axis t s r A) → Directions (Fin t) (Fin s) (Fin r)

variable (e : B ⊕ G ≃ Axis t s r A) (d : ChoiceOfRoots t s r A)

/-- Twice the differential at the base point $(0,\frac12)$ in §8.2. -/
def baseWeight (q : SignedPerm (Axis t s r A)) :=
  Directions.twiceWeight (residue e q) (unitSign q) 0 + (d q).twiceDelta

variable [Fintype A]

theorem periods (w : Axis t s r A → ℤ) : Periodic w ↔ Directions.Periods w := by
  rw [periodic_iff,Directions.Periods]
  exact ⟨fun h ↦ ⟨fun i ↦ h (inl i),fun k ↦ h (inr k)⟩,
    fun ⟨hp,hc⟩ i ↦ by cases i with
    | inl j => exact hp j
    | inr k => exact hc k⟩

theorem admissible (q : SignedPerm (Axis t s r A)) :
    Periodic (baseWeight e d q) ↔ Directions.Colors (residue e q) :=
  (periods _).trans (admissible_iff e q (d q) 0)

/-- The complete family on a fixed matrix Cartan, before real conjugacy.
The real normalizer acts on the identification and on all characters. -/
structure Parameter (e : B ⊕ G ≃ Axis t s r A) (d : ChoiceOfRoots t s r A) where
  chart : SignedPerm (Axis t s r A)
  family : Gamma (lattice e chart) (baseWeight e d chart)

variable {e d}

def toLocal (x : Parameter e d) : LocalParameter e :=
  ⟨x.chart,x.family.split,(admissible e d _).mp x.family.admissible⟩

def ofLocal (d : ChoiceOfRoots t s r A) (x : LocalParameter e) : Parameter e d :=
  ⟨x.chart,(Gamma.components _ ((admissible e d x.chart).mpr x.valid)).symm x.component⟩

theorem ofLocal_toLocal (x : Parameter e d) : ofLocal d (toLocal x) = x := by
  obtain ⟨q,γ⟩ := x
  exact congrArg (Parameter.mk q)
    ((Gamma.components (lattice e q) γ.admissible).symm_apply_apply γ)

theorem toLocal_ofLocal (d : ChoiceOfRoots t s r A) (x : LocalParameter e) :
    toLocal (ofLocal d x) = x := by
  refine LocalParameter.ext rfl ?_
  exact (Gamma.components (lattice e x.chart)
    ((admissible e d x.chart).mpr x.valid)).apply_symm_apply x.component

def identify (e : B ⊕ G ≃ Axis t s r A) (d : ChoiceOfRoots t s r A) :
    Parameter e d ≃ LocalParameter e where
  toFun := toLocal
  invFun := ofLocal d
  left_inv := ofLocal_toLocal
  right_inv := toLocal_ofLocal d

def realize (e : B ⊕ G ≃ Axis t s r A) (d : ChoiceOfRoots t s r A) :
    Frame e ≃ Parameter e d := (Frame.localEquiv e).trans (identify e d).symm

theorem realize_chart (d : ChoiceOfRoots t s r A) (v : Frame e) :
    (realize e d v).chart = v.chart := rfl

theorem realize_split (d : ChoiceOfRoots t s r A) (v : Frame e) :
    (realize e d v).family.split = Split.character v.actual :=
  congrArg LocalParameter.component (toLocal_ofLocal d v.extract)

end Langlands

end BMSZ.Counting.CartanB
