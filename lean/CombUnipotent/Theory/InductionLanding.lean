import CombUnipotent.Theory.InductionCharacters

/-! # Deduce the geometric cut from ambient character evaluation -/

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

variable {b : AmbientInduction D C h z L} {R S : Type}
  {rel : C.Unip xs s z → S → Prop}

/-- The ambient coherent inclusion and a comparison on irreducible
representatives. The incidence relation describes identity,
restriction, or restriction followed by an orientation projection. -/
structure CharacterWall (b : AmbientInduction D C h z L)
    {R S : Type} (rel : C.Unip xs s z → S → Prop) where
  model : WallProduct
  left : L.model.U → model.U
  first : b.bad.Factor left
  right : R ↪ model.R
  view : S ↪ model.S
  χ : CharacterCoordinates T s z model.S
  irreducible : ∀ (a : C.Unip xs s z) i, χ.read (T.rep s z a.val) i =
    if ∃ v, rel a v ∧ view v = i then 1 else 0

namespace CharacterWall
variable (d : CharacterWall b (R := R) rel)

def value (x : L.model.U) (y : R) : d.model.S →₀ ℂ :=
  d.model.t.irr.repr
    (d.model.wall (d.model.b.irr (d.left x) ⊗ₜ[ℂ] d.model.g.irr (d.right y)))

/-- Agreement on the ambient irreducible basis, including every
coordinate outside the proposed orbit packet. -/
def Agrees (x : L.model.U) (v : C.Residual xs s z) (y : R) : Prop :=
  ∀ i, d.value x y i = (d.χ.read (T.rep s z (b.ind (x,v))) i : ℂ)

def Covers := ∀ x y, ∃ v, d.Agrees x v y

omit [LocalAssumptions D] in
theorem delta (x : L.model.U) (y : R) :
    d.value x y = Finsupp.single (d.model.join (d.left x,d.right y)) 1 := by
  rw [value,d.model.join_irr,Module.Basis.repr_self]

variable (e : b.Tested)

include e in
theorem lands (x : L.model.U) (y : R) (hxy : ∃ v, d.Agrees x v y) :
    d.model.join (d.left x,d.right y) ∈ Set.range d.view := by
  obtain ⟨v,hv⟩ := hxy
  let k := d.model.join (d.left x,d.right y)
  by_contra hn
  have he := d.χ.outside (b.series e (x,v)) (d.χ.cw (b.cw _)) k (fun a ↦ by
    rw [d.irreducible,ite_eq_right]
    rintro ⟨u,_,hu⟩
    exact hn ⟨u,hu⟩)
  have hi := hv k
  rw [he,d.delta,Finsupp.single_eq_same] at hi
  exact one_ne_zero hi

def cut (e : b.Tested) (H : d.Covers) : ReductionWall b.bad R S where
  model := d.model
  left := d.left
  first := d.first
  right := d.right
  view := d.view
  cut x y := by
    rw [d.model.join_irr,d.model.t.irr.self_mem_span_image]
    exact d.lands e x y (H x y)

theorem incidence (H : d.Covers) {x : L.model.U} {v : C.Residual xs s z} {y : R}
    (hxy : d.Agrees x v y) (u : S) :
    (b.multiplicity e (x,v)).sum (fun a n ↦ if rel a u then n else 0) =
      if u = (d.cut e H).lower (x,y) then 1 else 0 := by
  have hχ := d.χ.incidence (b.series e (x,v)) (d.χ.cw (b.cw _)) (d.view u) (fun a ↦ rel a u) (by
    intro a
    rw [d.irreducible]
    simp [d.view.injective.eq_iff])
  apply Nat.cast_injective (R := ℂ)
  rw [← hχ]
  have hi := hxy (d.view u)
  have hv : d.value x y = Finsupp.single (d.view ((d.cut e H).lower (x,y))) 1 :=
    (congrArg d.model.t.irr.repr ((d.cut e H).lower_class x y)).trans
      (Module.Basis.repr_self _ _)
  rw [hv,Finsupp.single_apply,d.view.injective.eq_iff,eq_comm] at hi
  split <;> rename_i hu
  · rw [ite_eq_left hu] at hi
    simpa using hi
  · rw [ite_eq_right hu] at hi
    simpa using hi

end CharacterWall

end BMSZ.Theory
