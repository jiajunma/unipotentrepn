import CombUnipotent.Theory.InductionLanding

/-! # Full coordinates, the first orientation and determinant twisting -/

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

variable {D : LocalData} {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
open PacketWeight
open Counting.Continuation
open scoped TensorProduct

variable {b : AmbientInduction D C h z L} {R S : Type}
  {rel : C.Unip xs s z → S → Prop}

namespace CharacterWall

variable (e : b.Tested)

/-- The evaluation on the actual induced action recovers every
multiplicity without a hypothesis on its length. -/
theorem single (d : CharacterWall b (R := C.Residual xs s z) Eq)
    (k : ∀ x y, d.Agrees x y y) :
    ∃ w : ReductionWall b.bad (C.Residual xs s z) (C.Unip xs s z),
      w.Coordinates (b.multiplicity e) := by
  have H : d.Covers := fun x y ↦ ⟨y,k x y⟩
  refine ⟨d.cut e H,?_⟩
  intro x y u
  change d.value x y (d.view u) = _
  rw [k x y,d.χ.coefficient (b.series e (x,y)) (d.χ.cw (b.cw _)) (d.view u) u (by
    intro a
    rw [d.irreducible]
    simp [d.view.injective.eq_iff])]

variable [hClifford : Fact (LocalData.CliffordOn D)]

/-- In the positive very even case the coefficient comparison is
made only after restriction and projection to the first orientation. -/
theorem oriented (p : Sheet D (C.Unip xs s z)) (a : p.system.Oriented)
    (d : CharacterWall b (R := C.Residual xs s z)
      (fun x (y : {y // a.first y}) ↦ p.system.lies x y.val))
    (k : ∀ x y, d.Agrees x y y) :
    ∃ w : ReductionWall b.bad (C.Residual xs s z) {y // a.first y},
      ∀ u (y : {y // a.first y}), restrict p.system (b.multiplicity e u) y.val =
        if y = w.lower u then 1 else 0 := by
  have H : d.Covers := fun x y ↦ ⟨y,k x y⟩
  refine ⟨d.cut e H,?_⟩
  rintro ⟨x,v⟩ y
  by_cases hy : y = (d.cut e H).lower (x,v) <;>
    simpa [restrict,hy] using d.incidence e H (k x v) y

end CharacterWall

variable [hClifford : Fact (LocalData.CliffordOn D)]

/-- Determinant twisting on full characters before restriction.
Its effect on the composition series is a consequence of additivity. -/
structure DeterminantIdentity (b : AmbientInduction D C h z L)
    (p : Sheet D (C.Unip xs s z)) (q : Sheet D (C.Residual xs s z)) where
  χ : CharacterCoordinates T s z (C.Unip xs s z)
  basis : ∀ a i : C.Unip xs s z, χ.read (T.rep s z a.val) i = if a = i then 1 else 0
  induce : ∀ x v i, χ.read (T.rep s z (b.ind (x,q.system.det v))) (p.system.det i) =
    χ.read (T.rep s z (b.ind (x,v))) i

namespace DeterminantIdentity
variable {p : Sheet D (C.Unip xs s z)} {q : Sheet D (C.Residual xs s z)}
  (d : DeterminantIdentity b p q) (e : b.Tested)

include d in
theorem twist (x : L.model.U) (v : C.Residual xs s z) :
    b.multiplicity e (x,q.system.det v) = push p.system.det (b.multiplicity e (x,v)) := by
  ext i
  obtain ⟨i,rfl⟩ := p.system.det_involutive.surjective i
  have h := d.induce x v i
  rw [d.χ.coefficient (b.series e _) (d.χ.cw (b.cw _)) _ _ (fun a ↦ d.basis a _),
    d.χ.coefficient (b.series e _) (d.χ.cw (b.cw _)) _ _ (fun a ↦ d.basis a _)] at h
  rw [push,Finsupp.mapDomain_apply_of_injective p.system.det_involutive.injective]
  exact_mod_cast h

end DeterminantIdentity

end BMSZ.Theory
