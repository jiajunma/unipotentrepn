import CombUnipotent.Cartans.RealFrameQStabilizer

/-! # A table of actual returning subgroups and quadratic characters -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Cartans

structure Entry (W : Type) [Group W] where
  stab : Subgroup W
  sign : stab →* ℂ
  quadratic : ∀ z, sign z * sign z = 1

namespace Entry
variable {W : Type} [Group W]

theorem ext {A B : Entry W} (he : A.stab = B.stab)
    (hs : ∀ (x : A.stab) (y : B.stab), x.val = y.val → A.sign x = B.sign y) : A = B := by
  obtain ⟨S,a,ha⟩ := A
  obtain ⟨T,b,hb⟩ := B
  change S = T at he
  subst T
  have h : a = b := MonoidHom.ext fun x ↦ hs x x rfl
  subst b
  rfl

variable {Z : Type} (L : Z → Line W)
  (hq : ∀ z x, (L z).sign x * (L z).sign x = 1)

def finite (z : Z) : Entry W where
  stab := (L z).incl.range
  sign := (L z).sign.comp (Rows.index L z).symm.toMonoidHom
  quadratic x := hq z ((Rows.index L z).symm x)

variable {J : Type} [Group J] [Finite W] [Fintype Z]
  (ι : J →* W) (hi : Function.Injective ι)

def table (R : Z → Entry W) : OrbitTable J where
  ambient := W
  incl := ι
  inj := hi
  C := Z
  stab z := (R z).stab
  sign z := (R z).sign
  quadratic z := (R z).quadratic

theorem table_eq (R : Z → Entry W) (h : ∀ z, R z = finite L hq z) :
    table ι hi R = Rows.table ι hi L hq := by
  rw [funext h]
  rfl

end Entry

end BMSZ.Counting.CartanQ.Langlands
