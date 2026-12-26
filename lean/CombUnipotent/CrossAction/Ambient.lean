import CombUnipotent.CrossAction.Induction

/-! # The full cross-action group before restriction to integral roots -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H I J V W : Type} [Group G] [Group H] [Group I] [Group J]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

open Cartans
variable {B : OrbitTable I} {P : OrbitTable J} {T : OrbitTable G}

def component (T : OrbitTable G) (c : T.C) : FDRep ℂ T.ambient :=
  FDRep.of (ind (T.stab c).subtype (characterLine (T.sign c)))

def Standard (T : OrbitTable G) (ρ : Representation ℂ T.ambient V) : Prop :=
  ∀ g, ρ.character g = ∑ c, (realize (component T c)).character g

omit [FiniteDimensional ℂ V] in
theorem Standard.restrict {ρ : Representation ℂ T.ambient V} (h : Standard T ρ) :
    T.Standard (ρ.comp T.incl) := fun g ↦ h (T.incl g)

def pair (a : B.C) (b : P.C) : FDRep ℂ (B.ambient × P.ambient) :=
  FDRep.of (outer (realize (component B a)) (realize (component P b)))

theorem Standard.product {ρ : Representation ℂ B.ambient V} {σ : Representation ℂ P.ambient W}
    (hb : Standard B ρ) (hp : Standard P σ) (x : B.ambient × P.ambient) :
    (outer ρ σ).character x =
      ∑ u : B.C × P.C, (realize (pair (B := B) (P := P) u.1 u.2)).character x := by
  obtain ⟨x,y⟩ := x
  rw [char_outer,hb,hp,Fintype.sum_prod_type,sum_mul_sum]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ (char_outer _ _ x y).symm

/-- The stabilizer and its imaginary-root sign for one matched parameter. -/
structure At (φ : B.ambient × P.ambient →* T.ambient) (a : B.C) (b : P.C) (c : T.C) where
  equiv : (B.stab a × P.stab b) ≃ T.stab c
  shift : T.ambient
  square (x : B.stab a) (y : P.stab b) :
    (equiv (x,y)).val * shift = shift * φ (x.val,y.val)
  sign (x : B.stab a) (y : P.stab b) :
    T.sign c (equiv (x,y)) = B.sign a x * P.sign b y

theorem At.character {φ : B.ambient × P.ambient →* T.ambient} {a : B.C} {b : P.C} {c : T.C}
    (d : At (B := B) (P := P) (T := T) φ a b c) :
    (ind φ (realize (pair (B := B) (P := P) a b))).character =
      (realize (component T c)).character := by
  let A := characterLine (B.sign a)
  let D := characterLine (P.sign b)
  let i := (B.stab a).subtype
  let j := (P.stab b).subtype
  have he : (ind φ (ind (i.prodMap j) (outer A D))).character =
      (ind φ (realize (pair (B := B) (P := P) a b))).character := by
    let := Fintype.ofFinite T.ambient
    let := Fintype.ofFinite B.ambient
    let := Fintype.ofFinite P.ambient
    funext g
    rw [ind_char,ind_char,outer_ind]
    rfl
  rw [← he,trans]
  apply transport _ (T.stab c).subtype _ (characterLine (T.sign c)) d.equiv d.shift
  · rintro ⟨x,y⟩
    exact d.square x y
  · rintro ⟨x,y⟩
    rw [char_outer,line_char]
    exact (d.sign x y).trans (by rw [← line_char,← line_char (P.sign b)])

end BMSZ.Counting.CrossAction
