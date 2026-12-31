import CombUnipotent.Theory.InductionSingle

/-! # Conjugation and Clifford multiplicities from the restriction of an induced character -/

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

variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
open PacketWeight
open Counting.Continuation
open scoped TensorProduct

variable {b : AmbientInduction D C h z L} {R S : Type}
  {rel : C.Unip xs s z → S → Prop}

/-- A restriction concentrated at a single connected representation
is invariant under the other component. -/
theorem PacketWeight.conj_fixed {U S : Type} {c : Clifford U S} {w : U →₀ ℕ} {y : S}
    (h : ∀ t, restrict c w t = if t = y then 1 else 0) : c.conj y = y := by
  obtain ⟨x,hx,hxy⟩ := one_of_restriction h
  have hp := positive (w := w) (x := x) (by simp [hx,PacketWeight.atom]) (c.lies_conj hxy)
  rw [h] at hp
  split at hp
  · assumption
  · contradiction

namespace CharacterWall
variable {p : Sheet D (C.Unip xs s z)} {q : Sheet D (C.Residual xs s z)}

/-- Restriction to the connected group when the good orthogonal
factor is nonempty. The normalizing square follows from the
restriction equality, including at singular parameters. -/
theorem double (e : b.Tested) (f : ∀ v, q.system.det v ≠ v)
    (d : CharacterWall b (R := q.sub) p.system.lies)
    (k : ∀ x v y, q.system.lies v y → d.Agrees x v y)
    (t : DeterminantIdentity b p q) :
    ∃ u : ReductionWall b.bad q.sub p.sub,
      Clifford.Normalizes p.system q.system u.lower ∧
      Compatibility p.system q.system u.lower (b.multiplicity e) := by
  have H : d.Covers := by
    intro x y
    obtain ⟨v,hv⟩ := q.system.above y
    exact ⟨v,k x v y hv⟩
  let u := d.cut e H
  have hr (x : L.model.U) (v : C.Residual xs s z) (y : q.sub)
      (hy : q.system.lies v y) (j : p.sub) :
      restrict p.system (b.multiplicity e (x,v)) j = if j = u.lower (x,y) then 1 else 0 :=
    d.incidence e H (k x v y hy) j
  refine ⟨u,?_,?_,t.twist e⟩
  · intro x y
    obtain ⟨v,hv⟩ := q.system.above y
    rw [q.system.free_iff.mp f y]
    exact PacketWeight.conj_fixed (hr x v y hv)
  · intro x v j
    obtain ⟨y,hy⟩ := q.system.below v
    rw [hr x v y hy]
    have hn {r} (h : q.system.lies v r) := q.system.unique_below f h hy
    symm
    split
    · rename_i he
      let : Unique {r // q.system.lies v r ∧ j = u.lower (x,r)} :=
        ⟨⟨⟨y,hy,he⟩⟩,fun a ↦ Subtype.ext (hn a.property.1)⟩
      exact Nat.card_unique
    · rename_i he
      have : IsEmpty {r // q.system.lies v r ∧ j = u.lower (x,r)} :=
        ⟨fun a ↦ he (a.property.2.trans (congrArg (fun r ↦ u.lower (x,r)) (hn a.property.1)))⟩
      simp

end CharacterWall

end BMSZ.Theory
