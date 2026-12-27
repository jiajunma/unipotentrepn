import CombUnipotent.Theory.OscillatorModel

/-! # A single class recursion for all six towers -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open RowCharacters

variable {S : Stage} {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {x : ℕ}

/-- Choose coordinates for the dual pair. These only use the signatures
of the two rows, independently of the class of the input. -/
structure TowerForms (M : LiftPlan) (C : Charts T) : Prop where
  models : ∀ {ys : DualPart} (p : Paint ys), background (M.obj p) ∈ C.models
  pairs : ∀ {ys : DualPart} {y : ℕ} (p : Paint (y :: ys)),
    T.pair p.kind p.sign p.tail.sign

namespace TowerForms
variable (b : TowerForms M C)
include b

theorem out (p : Paint xs) : Position C (M.obj p) p.kind p.sign :=
  ⟨b.models p,(M.labels p).kind,(M.labels p).sign⟩

theorem src (p : Paint (x :: xs)) : Position C (M.obj p.tail) p.kind.dual p.tail.sign :=
  ⟨b.models p.tail,((M.labels p.tail).kind).trans p.dual,(M.labels p.tail).sign⟩

end TowerForms

/-- Input classes at rank zero, actions by the two characters,
and a tensor model for each dual pair. No identification of a
nonempty lift with a tower class occurs among the fields. -/
structure TowerPlan (M : LiftPlan) (C : Charts T) where
  forms : TowerForms M C
  chars : RowCharacters C
  origin : Paint [] → T.A
  line : ∀ p, C.Presents (M.rep p) (origin p)
  tensor : ∀ {ys : DualPart} {y : ℕ} (p : Paint (y :: ys))
    (a : T.A), a ∈ T.cw p.kind.dual p.tail.sign →
    Nonempty (OscillatorModel (forms.out p) (forms.src p) (M.next p).Ω a)

namespace TowerPlan
variable (b : TowerPlan M C)

def rep : {ys : DualPart} → Paint ys → T.A
  | [], p => b.origin p
  | _ :: _, p =>
    (b.chars.neg p.kind p.sign (bit p.after)).perm
      (T.lift p.kind p.sign p.tail.sign
        ((b.chars.det p.tail.kind p.tail.sign (bit p.before)).perm (rep p.tail)))

theorem step (p : Paint (x :: xs)) :
    b.rep p = (b.chars.neg p.kind p.sign (bit p.after)).perm
      (T.lift p.kind p.sign p.tail.sign
        ((b.chars.det p.kind.dual p.tail.sign (bit p.before)).perm (b.rep p.tail))) := by
  rw [rep,p.dual]

/-- This is the representation recursion used by the source comparison
in Theorem 5.2. The two irreducibility fields are proved by intertwiners. -/
def ordinary : Recursion T where
  det s z e := (b.chars.det s z e).perm
  negative s z e := (b.chars.neg s z e).perm
  trivial := b.chars.id_det
  det_irr h e := (b.chars.det _ _ e).irr.mpr h
  negative_irr h e := (b.chars.neg _ _ e).back h
  rep p := b.rep (ordinaryPaint p)
  pairs p := b.forms.pairs (ordinaryPaint p)
  eq_3_16 p := by
    rw [rep,before,after]
    rfl

variable {D : LocalData} [LocalAssumptions D]

theorem presents (ht : T ∈ D.towers) (p : Paint xs) :
    C.Presents (M.rep p) (b.rep p) := by
  induction xs with
  | nil => exact b.line p
  | cons y ys ih =>
    have u := b.forms.out p
    have v := b.forms.src p
    rw [M.recursion p,b.step p]
    exact OscillatorModel.quotient (R := M.next p) u v (Tower.howeCW ht)
      (b.forms.pairs p) (b.tensor p) (b.chars.det _ _ (bit p.before))
      (b.chars.neg _ _ (bit p.after))
      (b.chars.input (M.row p).characters (M.labels p.tail) v)
      (b.chars.output (M.row p).characters (M.labels p) u) (ih p.tail)

def star (ht : T ∈ D.towers) : StarSeries M C where
  rep p _ := b.rep p
  models p _ := b.presents ht p

theorem ordinarySeries (ht : T ∈ D.towers)
    (h : ∀ {R : Stage}, background R ∈ C.models → CharacterLaw R) :
    OrdinarySeries M C b.ordinary where
  models p := b.presents ht (ordinaryPaint p)
  determinant {R Y a} ho ha := by
    let u : Position C R R.sig.kind R.signs := ⟨ha.choose,rfl,rfl⟩
    exact u.twist ha (b.chars.det _ _ 1) (b.chars.pull_det u ho)
  characters := h

def packet (ht : T ∈ D.towers)
    (h : ∀ {R : Stage}, background R ∈ C.models → CharacterLaw R) : GoodPacket M C :=
  ⟨b.ordinary,b.ordinarySeries ht h,b.star ht⟩

end TowerPlan

end BMSZ.Theory
