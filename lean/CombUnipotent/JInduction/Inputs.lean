import CombUnipotent.JInduction.Special
import CombUnipotent.JInduction.Product

/-! # Special labels as full, restricted, or split simple representations -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open DualPart Orbit Symbols Paired
variable {p q : Weyl.Pair} {I J : Type} [Fintype I] [Fintype J] {l r : Bool}

abbrev Alphabet (p : Weyl.Pair) := Fin p.1.card ⊕ Fin p.2.card

abbrev signedLabel (p : Weyl.Pair) (e : Alphabet p ≃ I) :=
  label e (Source.part p.1) (Source.part p.2)

theorem target_pair (p : Weyl.Pair) : target (Source.part p.1) (Source.part p.2) = p := by
  simp [target]

theorem signed_degree (p : Weyl.Pair) (e : Alphabet p ≃ I) :
    First (occurrence (MonoidHom.id _) (signedLabel p e)) (b p) := by
  have h := label_first e (Source.part p.1) (Source.part p.2)
  rw [target_pair] at h
  exact h

theorem strict_degree (p : Weyl.Pair) (e : Alphabet p ≃ I) (h : p.2.card < p.1.card) :
    First (occurrence (even I).subtype (down (signedLabel p e))) (b p) := by
  have : Nonempty I := ⟨e (.inl ⟨0,by omega⟩)⟩
  have hf := even_first e (Source.part p.1) (Source.part p.2) h
  rw [target_pair] at hf
  exact hf

theorem strict_simple (p : Weyl.Pair) (e : Alphabet p ≃ I) (h : p.2.card < p.1.card) :
    (down (signedLabel p e)).IsIrreducible := by
  have : Nonempty I := ⟨e (.inl ⟨0,by omega⟩)⟩
  exact even_simple e (Source.part p.1) (Source.part p.2) (by
    rw [Source.part_eq, Source.part_eq]
    exact fun he ↦ h.ne (congrArg YoungDiagram.card he.symm))

/-- A representation on the full signed group or its even subgroup, together
with a full label in whose restriction it occurs. -/
structure Input (p : Weyl.Pair) (full : Bool) where
  K : Type
  G : Type
  [letters : Fintype K]
  [group : Group G]
  [finite : Finite G]
  frame : Alphabet p ≃ K
  incl : G →* SignedPerm K
  inj : Function.Injective incl
  image (g : SignedPerm K) : g ∈ Set.range incl ↔ full = true ∨ parity g = 1
  rep : FDRep ℂ G
  simple : (realize rep).IsIrreducible
  first : First (occurrence incl (realize rep)) (b p)
  over : 0 < finrank ℂ ((realize rep).IntertwiningMap ((signedLabel p frame).comp incl))

attribute [instance] Input.letters Input.group Input.finite

namespace Input

abbrev action (S : Input p l) := realize S.rep

def full (p : Weyl.Pair) : Input p true where
  K := Alphabet p
  G := SignedPerm (Alphabet p)
  frame := Equiv.refl _
  incl := MonoidHom.id _
  inj := Function.injective_id
  image g := iff_of_true ⟨g,rfl⟩ (Or.inl rfl)
  rep := FDRep.of (signedLabel p (Equiv.refl _))
  simple := label_simple _ _ _
  first := signed_degree _ _
  over := by
    let A := signedLabel p (Equiv.refl _)
    have : A.IsIrreducible := label_simple _ _ _
    exact Nat.one_pos.trans_eq (IsIrreducible.finrank_intertwiningMap_self A).symm

theorem even_image (g : SignedPerm I) :
    g ∈ Set.range (even I).subtype ↔ false = true ∨ parity g = 1 := by
  simp only [Bool.false_eq_true, false_or]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.prop, fun h ↦ ⟨⟨g,h⟩,rfl⟩⟩

def strict (p : Weyl.Pair) (h : p.2.card < p.1.card) : Input p false where
  K := Alphabet p
  G := even (Alphabet p)
  frame := Equiv.refl _
  incl := (even _).subtype
  inj := Subtype.val_injective
  image := even_image
  rep := FDRep.of (down (signedLabel p (Equiv.refl _)))
  simple := strict_simple _ _ h
  first := strict_degree _ _ h
  over := by
    let A := down (signedLabel p (Equiv.refl _))
    have : A.IsIrreducible := strict_simple _ _ h
    exact Nat.one_pos.trans_eq (IsIrreducible.finrank_intertwiningMap_self A).symm

def split (P : YoungDiagram) (i : Branch) : Input (P,P) false where
  K := Doubled (Fin P.card)
  G := even (Doubled (Fin P.card))
  frame := half _
  incl := (even _).subtype
  inj := Subtype.val_injective
  image := even_image
  rep := FDRep.of (chosen (Source.part P) i)
  simple := chosen_simple _ _
  first := by
    have he := chosen_first (Source.part P) i
    rw [target_pair (P,P)] at he
    exact he
  over := Nat.one_pos.trans_eq (chosen_lies_over _ _).symm

def oriented (p : Weyl.Pair) (i : Branch) (h : Oriented p) : Input p false :=
  if he : p.1 = p.2 then
    (show (p.1,p.1) = p from Prod.ext rfl he) ▸ split p.1 i
  else strict p (h.resolve_left he)

def atLabel (p : Weyl.Pair) (fullGroup : Bool) (i : Branch)
    (h : fullGroup = false → Oriented p) : Input p fullGroup :=
  match fullGroup with
  | true => full p
  | false => oriented p i (h rfl)

end Input

end BMSZ.Counting.JInduction
