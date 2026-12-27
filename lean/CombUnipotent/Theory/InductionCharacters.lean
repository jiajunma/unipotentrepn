import CombUnipotent.Theory.InductionAmbient

/-! # Evaluate an additive character on the actual smooth action -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.StarExact Analysis.QuotientDual Topology

variable {D : LocalData} [LocalAssumptions D] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
open PacketWeight
open Counting.Continuation
open scoped TensorProduct

/-- Coordinates of an additive character on a family of irreducibles.
The defining equalities only involve finite length objects. This permits
restriction and projection onto a summand of the Grothendieck space.
In particular, additivity is not required on arbitrary discontinuous
extensions of two smooth representations. -/
structure CharacterCoordinates (T : Tower) (s : Kind) (z : Signs) (I : Type) where
  dom : Set (Action (T.G s z))
  cw : ∀ {a}, a ∈ T.cw s z → T.rep s z a ∈ dom
  read : Action (T.G s z) → I → ℂ
  zero : ∀ X ∈ dom, Subsingleton X.V → ∀ i, read X i = 0
  add : ∀ {X Y : Action (T.G s z)} {a : T.A}, T.Irr s z a →
    UnitaryLift.ShortExact X Y (T.rep s z a) → Y ∈ dom →
    X ∈ dom ∧ ∀ i, read Y i = read X i + read (T.rep s z a) i

namespace CharacterCoordinates
variable {I : Type} (χ : CharacterCoordinates T s z I)
  {w : T.A →₀ ℕ} {X : Action (T.G s z)}

theorem sum (e : T.Factors s z X w) (hx : X ∈ χ.dom) (i : I) :
    χ.read X i = w.sum (fun x n ↦ (n : ℂ) * χ.read (T.rep s z x) i) := by
  induction e with
  | zero h => rw [χ.zero _ hx h,Finsupp.sum_zero_index]
  | step a ha e tail ih =>
    obtain ⟨ht,he⟩ := χ.add ha e hx
    rw [he i,ih ht,Finsupp.sum_add_index' (by simp)
      (by intros; rw [Nat.cast_add,add_mul]),PacketWeight.atom,Finsupp.sum_single_index (by simp),Nat.cast_one,one_mul,add_comm]

theorem on_packet {w : C.Unip xs s z →₀ ℕ}
    (e : T.Factors s z X (Finsupp.mapDomain Subtype.val w)) (hx : X ∈ χ.dom) (i : I) :
    χ.read X i = w.sum (fun x n ↦ (n : ℂ) * χ.read (T.rep s z x.val) i) := by
  rw [χ.sum e hx,Finsupp.sum_mapDomain_index_inj Subtype.val_injective]

theorem incidence {w : C.Unip xs s z →₀ ℕ}
    (e : T.Factors s z X (Finsupp.mapDomain Subtype.val w)) (hx : X ∈ χ.dom) (i : I)
    (r : C.Unip xs s z → Prop)
    (h : ∀ a : C.Unip xs s z, χ.read (T.rep s z a.val) i = if r a then 1 else 0) :
    χ.read X i =
      ((w.sum (fun x n ↦ if r x then n else 0) : ℕ) : ℂ) := by
  rw [χ.on_packet e hx,Finsupp.sum,Finsupp.sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [h]
  split <;> simp

theorem coefficient {w : C.Unip xs s z →₀ ℕ}
    (e : T.Factors s z X (Finsupp.mapDomain Subtype.val w)) (hx : X ∈ χ.dom) (i : I) (x : C.Unip xs s z)
    (h : ∀ a : C.Unip xs s z, χ.read (T.rep s z a.val) i = if a = x then 1 else 0) :
    χ.read X i = (w x : ℂ) := by
  rw [χ.on_packet e hx]
  simp only [h,mul_ite,mul_one,mul_zero]
  rw [Finsupp.sum_ite_eq' w x (fun _ n ↦ (n : ℂ))]
  split
  · rfl
  · rename_i hx
    rw [Finsupp.notMem_support_iff.mp hx,Nat.cast_zero]

theorem outside {w : C.Unip xs s z →₀ ℕ}
    (e : T.Factors s z X (Finsupp.mapDomain Subtype.val w)) (hx : X ∈ χ.dom) (i : I)
    (h : ∀ a : C.Unip xs s z, χ.read (T.rep s z a.val) i = 0) :
    χ.read X i = 0 := by
  rw [χ.on_packet e hx]
  simp [h]

end CharacterCoordinates

end BMSZ.Theory
