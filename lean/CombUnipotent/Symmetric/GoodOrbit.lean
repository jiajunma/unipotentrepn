import CombUnipotent.Symmetric.Unique
import CombUnipotent.Symmetric.Unitary

/-! # The geometric top layer and the wavefront map in Counting Theorem 7.5 -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction Wreath.Source Continuation
open BMSZ.TypeA BMSZ.Orbit
variable {n m : ℕ} {P Q : YoungDiagram}
variable {xs : DualPart} {p : ℕ} {cv : Bool} {pq : Signs}
variable {U : Type} [Fintype U]

abbrev target (hs : xs.SortedGE) (p : ℕ) := point (secondary hs p) (primary hs p)

abbrev atPoint (hs : xs.SortedGE) (p : ℕ) (ρ : space hs p) := Cells (target hs p) ρ

theorem bad_zero (hs : xs.SortedGE) (h : Good cv xs) :
    (secondary hs (required cv xs)).card = 0 := by
  have he : TypeA.other xs (required cv xs) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hm,hb⟩ := List.mem_filter.mp hi
    simp [h i hm] at hb
  rw [secondary,card_diagram,he]
  rfl

def AtOrbit (hs : xs.SortedGE) (p : ℕ)
    (l : Index (secondary hs p).card (primary hs p).card) : Prop :=
  ∀ k, top (partitionDiagram l.1) k + top (partitionDiagram l.2) k = top (diagram xs hs) k

theorem good_top (hs : xs.SortedGE) (h : Good cv xs)
    (l : Index (secondary hs (required cv xs)).card (primary hs (required cv xs)).card) :
    AtOrbit hs (required cv xs) l ↔ l = target hs (required cv xs) := by
  let p := required cv xs
  have hn : (secondary hs p).card = 0 := bad_zero hs h
  have he : partitionDiagram l.1 = secondary hs p := by
    have hz : (partitionDiagram l.1).card = 0 := (partitionDiagram_card l.1).trans hn
    exact YoungDiagram.ext ((card_eq_zero.mp hz).trans (card_eq_zero.mp hn).symm)
  constructor
  · intro hl
    refine Prod.ext (partitionDiagram_injective (he.trans (part_eq _).symm))
      (partitionDiagram_injective (Eq.trans ?_ (part_eq _).symm))
    apply top_ext
    intro k
    have hk := hl k
    rw [he,← top_add hs p k] at hk
    exact add_left_cancel hk
  · rintro rfl k
    simp only [part_eq,top_add]

variable {hs : xs.SortedGE} {ρ : space hs (required cv xs)}

abbrev OverOrbit (D : atPoint hs (required cv xs) ρ) :=
  {c : D.Level // AtOrbit hs (required cv xs) (D.label c.val)}

def asOrbit (D : atPoint hs (required cv xs) ρ) (h : Good cv xs) :
    D.Top ≃ OverOrbit D := Equiv.subtypeEquivRight fun c ↦ (good_top hs h (D.label c.val)).symm

/-- The cell theorem and preservation of wavefront closure under
nonzero translation. Neither provides a bijection on U. -/
structure Wavefront (D : atPoint hs (required cv xs) ρ) (e : D.Translation U)
    {X : Type} (cl : SignFixed (diagram xs hs) pq → X) (wf : U → X) where
  irreducible (c : D.C) : AtOrbit hs (required cv xs) (D.label c) →
    (realize (D.cell c)).IsIrreducible
  orbits : OverOrbit D ≃ SignFixed (diagram xs hs) pq
  separated : Function.Injective cl
  translate (u : U) (c : OverOrbit D) : (e.lift u).1 = c.val → wf u = cl (orbits c)

namespace Wavefront
variable {D : atPoint hs (required cv xs) ρ} {e : D.Translation U}
  {X : Type} {cl : SignFixed (diagram xs hs) pq → X} {wf : U → X}
  (F : Wavefront D e cl wf)

omit [Fintype U] in
include F in
theorem simple (h : Good cv xs) : D.SimpleTop :=
  fun c hc ↦ F.irreducible c ((good_top hs h _).mpr hc)

def eq_7_12 (hb : e.basal = D.slice.basal) (h : Good cv xs) :
    U ≃ SignFixed (diagram xs hs) pq :=
  (D.topEquiv e hb (F.simple h)).trans ((asOrbit D h).trans F.orbits)

theorem closure (hb : e.basal = D.slice.basal) (h : Good cv xs) (u : U) :
    wf u = cl (F.eq_7_12 hb h u) :=
  F.translate u (asOrbit D h (D.topEquiv e hb (F.simple h) u)) rfl

include F in
theorem thm_7_5 (hb : e.basal = D.slice.basal) (h : Good cv xs) :
    ∃ f : U ≃ SignFixed (diagram xs hs) pq,
      ∀ u o, wf u = cl o ↔ f u = o :=
  ⟨F.eq_7_12 hb h,fun u o ↦ by rw [F.closure hb h u,F.separated.eq_iff]⟩

end Wavefront

end BMSZ.Counting.Symmetric
