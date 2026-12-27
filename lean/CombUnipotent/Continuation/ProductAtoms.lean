import CombUnipotent.Continuation.Exhaustion

/-! # Simple products, their supports and exact equality of their tags -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal

variable {c d : Component} {p p' q q' : Pair}

theorem whole_trace (c : Component) (i : Wreath.Index c.S.rank) :
    ((signed c.I).action i).character =
      (whole c (JInduction.pair i) (pair_rank i)).action.character := by
  apply (simple_pos ((signed c.I).simple i) (label_simple _ _ _)).mp
  have hl := label_pair (JInduction.chart c.I i) (c.S.chart (pair_rank i))
    i.2.1 i.2.2 (part (partitionDiagram i.2.1)) (part (partitionDiagram i.2.2))
  refine Nat.zero_lt_one.trans_eq (hl.trans (ite_eq_left ?_)).symm
  exact ⟨(part_eq _).symm,(part_eq _).symm⟩

abbrev item (hp : Ranked c p) (hq : Ranked d q) (u v : Bool) (a b : Branch) :=
  outer (atomRep hp u a) (atomRep hq v b)

theorem item_simple (hp : Ranked c p) (hq : Ranked d q) (u v : Bool) (a b : Branch) :
    (item hp hq u v a b).IsIrreducible := by
  have := atom_simple hp u a
  have := atom_simple hq v b
  apply simple_of_end
  rw [item,outer_hom,IsIrreducible.finrank_intertwiningMap_self,
    IsIrreducible.finrank_intertwiningMap_self,one_mul]

theorem item_iff (hp : Ranked c p) (hq : Ranked d q) (hp' : Ranked c p') (hq' : Ranked d q')
    (u v : Bool) (a b a' b' : Branch) :
    (item hp hq u v a b).character = (item hp' hq' u v a' b').character ↔
      (tag c.b.full a p, tag d.b.full b q) = (tag c.b.full a' p',tag d.b.full b' q') := by
  have pos (x y : ℕ) : 0 < x * y ↔ 0 < x ∧ 0 < y := by
    simp [Nat.pos_iff_ne_zero]
  rw [← simple_pos (item_simple hp hq u v a b) (item_simple hp' hq' u v a' b'),
    item,item,outer_hom,pos,atom_pair,atom_pair,Prod.mk.injEq]

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ (factorGroup c × factorGroup d) V)

theorem item_support (hp : Ranked c p) (hq : Ranked d q) (u v : Bool)
    (h : 0 < finrank ℂ (ρ.IntertwiningMap (outer (stock hp) (stock hq)))) :
    ∃ a b, 0 < finrank ℂ (ρ.IntertwiningMap (item hp hq u v a b)) := by
  have hl : ∃ a, 0 < finrank ℂ (ρ.IntertwiningMap (outer (atomRep hp u a) (stock hq))) := by
    by_cases hs : Split c p
    · have hh := hom_char_sum ρ (outer (stock hp) (stock hq))
        (outer (atomRep hp u .I) (stock hq)) (outer (atomRep hp u .II) (stock hq)) (by
          rintro ⟨g,k⟩
          rw [char_outer,char_outer,char_outer,atom_sum hp hs u,add_mul])
      rw [hh,Nat.add_pos_iff_pos_or_pos] at h
      exact h.elim (fun h ↦ ⟨.I,h⟩) (fun h ↦ ⟨.II,h⟩)
    refine ⟨.I,?_⟩
    rw [hom_same_char ρ _ (outer (stock hp) (stock hq)) (by
      funext ⟨g,k⟩
      rw [char_outer,char_outer,atom_ordinary hp hs])]
    exact h
  obtain ⟨a,ha⟩ := hl
  by_cases hs : Split d q
  · have hh := hom_char_sum ρ (outer (atomRep hp u a) (stock hq))
      (item hp hq u v a .I) (item hp hq u v a .II) (by
        rintro ⟨g,k⟩
        rw [item,item,char_outer,char_outer,char_outer,atom_sum hq hs v,mul_add])
    rw [hh,Nat.add_pos_iff_pos_or_pos] at ha
    exact ha.elim (fun h ↦ ⟨a,.I,h⟩) (fun h ↦ ⟨a,.II,h⟩)
  refine ⟨a,.I,?_⟩
  rw [hom_same_char ρ _ (outer (atomRep hp u a) (stock hq)) (by
    funext ⟨g,k⟩
    rw [item,char_outer,char_outer,atom_ordinary hq hs])]
  exact ha

end

/-- In each factor a chosen constituent of the ordered label. -/
theorem atom_in (hp : Ranked c p) (u : Bool) (a : Branch) :
    0 < finrank ℂ ((atomRep hp u a).IntertwiningMap (stock hp)) :=
  (stock_support _ hp u).mpr ⟨a,(atom_pair hp hp u a a).mpr rfl⟩

theorem item_in (hp : Ranked c p) (hq : Ranked d q) (u v : Bool) (a b : Branch) :
    0 < finrank ℂ ((item hp hq u v a b).IntertwiningMap (outer (stock hp) (stock hq))) := by
  rw [item,outer_hom]
  exact Nat.mul_pos (atom_in hp u a) (atom_in hq v b)

/-- Every simple of the product is one of the labelled representations,
including the cases where one or both integral factors have rank zero. -/
theorem item_cover {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (u v : Bool) (ρ : Representation ℂ (factorGroup c × factorGroup d) V)
    (hi : ρ.IsIrreducible) :
    ∃ (p q : Pair) (hp : Ranked c p) (hq : Ranked d q) (a b : Branch),
      ρ.character = (item hp hq u v a b).character := by
  let S := (signed c.I).tensor (signed d.I)
  let φ := (factorGroup c).subtype.prodMap (factorGroup d).subtype
  have hinj : Function.Injective φ := fun _ _ he ↦
    Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  obtain ⟨⟨i,j⟩,hh⟩ := restrict_cover S φ hinj ρ hi
  have hp : Ranked c (JInduction.pair i) := pair_rank i
  have hq : Ranked d (JInduction.pair j) := pair_rank j
  have ht : character ((S.action (i,j)).comp φ) = (outer (stock hp) (stock hq)).character := by
    funext ⟨g,k⟩
    change (outer ((signed c.I).action i) ((signed d.I).action j)).character (g.val,k.val) = _
    rw [char_outer,char_outer,whole_trace c i,whole_trace d j]
    rfl
  rw [hom_same_char _ _ _ ht] at hh
  obtain ⟨a,b,hab⟩ := item_support ρ hp hq u v hh
  exact ⟨_,_,hp,hq,a,b,(simple_pos hi (item_simple hp hq u v a b)).mp hab⟩

end BMSZ.Counting.Continuation
