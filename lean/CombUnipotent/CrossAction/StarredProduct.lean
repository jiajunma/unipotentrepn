import CombUnipotent.CrossAction.RootSign

/-! # Counting 6.15 on the full group from oriented parameters and imaginary roots -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Cartans
variable {G I J X Y Z : Type} [Group G] [Group I] [Group J]
  {B : OrbitTable I} {P : OrbitTable J} {T : OrbitTable G}
  [MulAction B.ambient X] [MulAction P.ambient Y] [MulAction T.ambient Z]

attribute [local instance] pairAction

namespace Atlas
variable {ι : B.ambient × P.ambient →* T.ambient} {m : X × Y → Z}
  (b : Atlas B X) (p : Atlas P Y) (t : Atlas T Z)
  (F : Frames ι m)
  {D : RootSign B} {E : RootSign P} {A : RootSign T}

/-- The root comparison is local to the pasted parameters. -/
def rootComparison (D : RootSign B) (E : RootSign P) (A : RootSign T) : Prop :=
  ∀ a d, RootSign.Separated D E A (toStab b p t F a d)

def layout (hi : Function.Injective ι) (h : F.Oriented)
    (hs : rootComparison b p t F D E A) : Layout B P T ι where
  orbits := orbits b p t F h
  chars a d :=
    { equiv := stabilizers b p t F hi h a d
      shift := shift b p t m (a,d)
      square := by
        intro x y
        let s := shift b p t m (a,d)
        change s * ι (x.val,y.val) * s⁻¹ * s = s * ι (x.val,y.val)
        rw [inv_mul_cancel_right]
      sign := RootSign.factor (hs a d) }

variable {V W U : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {ρ : Representation ℂ B.ambient V} {σ : Representation ℂ P.ambient W}
  {τ : Representation ℂ T.ambient U}

/-- Includes both zero-block cases, when the product is already the
full ambient group. -/
theorem starred (hi : Function.Injective ι) (h : F.Oriented)
    (hs : rootComparison b p t F D E A)
    (hb : Standard B ρ) (hp : Standard P σ) (ht : Standard T τ) :
    Nonempty (τ.Equiv (ind ι (outer ρ σ))) :=
  cor_6_15 (layout b p t F hi h hs) hb hp ht

end Atlas

end BMSZ.Counting.CrossAction
