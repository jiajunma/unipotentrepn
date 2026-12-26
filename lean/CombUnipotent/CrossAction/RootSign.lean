import CombUnipotent.CrossAction.Imaginary

/-! # Multiplicativity of the stabilizer character for the pasted Cartan -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Cartans
variable {G I J : Type} [Group G] [Group I] [Group J]
  {B : OrbitTable I} {P : OrbitTable J} {T : OrbitTable G}

/-- A realization of (4.6) by the action on the imaginary roots. -/
structure RootSign (T : OrbitTable G) where
  K : T.C → Type
  R : T.C → Type
  [group (c : T.C) : Group (K c)]
  [finite (c : T.C) : Fintype (R c)]
  system (c : T.C) : Imaginary (K c) (R c)
  χ (c : T.C) : K c →* ℂ
  rule (c : T.C) : (system c).Rule (χ c)
  into (c : T.C) : T.stab c →* K c
  sign (c : T.C) : T.sign c = (χ c).comp (into c)

attribute [instance] RootSign.group RootSign.finite

namespace RootSign
variable (A : RootSign T)

def onRoots (c : T.C) (x : T.stab c) := (A.system c).action (A.into c x)

theorem formula (c : T.C) (x : T.stab c) : T.sign c x = parity (A.onRoots c x) := by
  rw [A.sign,(A.system c).unique (A.rule c)]
  rfl

/-- (6.25) respects the two sets of imaginary roots after changing
the identification and the positive system. -/
def Separated (D : RootSign B) (E : RootSign P) (A : RootSign T)
    {a : B.C} {d : P.C} {c : T.C} (u : B.stab a × P.stab d → T.stab c) : Prop :=
  ∃ (e : D.R a ⊕ E.R d ≃ A.R c) (s : SignedPerm (A.R c)), ∀ (x : B.stab a) (y : P.stab d),
    A.onRoots c (u (x,y)) * s = s * rename e (Roots.blocks (D.onRoots a x,E.onRoots d y))

theorem factor {D : RootSign B} {E : RootSign P} {A : RootSign T}
    {a : B.C} {d : P.C} {c : T.C} {u : B.stab a × P.stab d → T.stab c}
    (h : Separated D E A u) (x : B.stab a) (y : P.stab d) :
    T.sign c (u (x,y)) = B.sign a x * P.sign d y := by
  obtain ⟨e,s,he⟩ := h
  have hh := congrArg parity (he x y)
  rw [map_mul,map_mul,parity_rename,Roots.blocks_parity,mul_comm (parity s)] at hh
  have hn : parity s ≠ 0 := by
    intro hz
    have := parity_sq s
    simp [hz] at this
  rw [A.formula,D.formula,E.formula]
  exact mul_right_cancel₀ hn hh

end RootSign

end BMSZ.Counting.CrossAction
