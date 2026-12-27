import CombUnipotent.Continuation.Atoms

/-! # Exact identification of irreducible characters with oriented tags -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal

section
variable {G V W : Type} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

theorem simple_pos (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) :
    0 < finrank ℂ (ρ.IntertwiningMap σ) ↔ ρ.character = σ.character := by
  constructor
  · intro he
    exact char_iso (equiv_of_pair ρ σ hρ hσ he).some
  · intro he
    rw [hom_same_char ρ σ ρ he.symm,IsIrreducible.finrank_intertwiningMap_self]
    exact zero_lt_one
end

variable {c : Component} {p q : Pair} {a b : Branch}

theorem atom_separate (hp : Ranked c p) (hs : Split c p) (u : Bool)
    (he : (atomRep hp u a).character = (atomRep hp u b).character) : a = b := by
  have hc : (chosen (part p.1) (turn u a)).character =
      (chosen (part p.1) (turn u b)).character := by
    funext g
    obtain ⟨k,rfl⟩ := (doubleEven hp hs).surjective g
    rw [← atom_split,← atom_split,he]
  have ht := mult_same_char (intoStar _) eta _ _ hc
  rw [chosen_test,chosen_test] at ht
  apply turn_inj u
  cases ha : turn u a <;> cases hb : turn u b <;> first | rfl | simp [hs.2.2,ha,hb] at ht

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ (factorGroup c) V)

theorem stock_support (hp : Ranked c p) (u : Bool) :
    0 < finrank ℂ (ρ.IntertwiningMap (stock hp)) ↔
      ∃ a, 0 < finrank ℂ (ρ.IntertwiningMap (atomRep hp u a)) := by
  by_cases hs : Split c p
  · rw [hom_char_sum _ _ _ _ (atom_sum hp hs u),Nat.add_pos_iff_pos_or_pos]
    constructor
    · exact fun h ↦ h.elim (fun hl ↦ ⟨.I,hl⟩) (fun hr ↦ ⟨.II,hr⟩)
    · rintro ⟨a,ha⟩
      cases a
      · exact Or.inl ha
      · exact Or.inr ha
  · exact ⟨fun h ↦ ⟨.I,by rwa [hom_same_char _ _ _ (atom_ordinary hp hs u .I)]⟩,by
      rintro ⟨a,ha⟩
      rwa [hom_same_char _ _ _ (atom_ordinary hp hs u a)] at ha⟩
end

theorem atom_same (hp : Ranked c p) (hq : Ranked c q) (u : Bool)
    (he : (atomRep hp u a).character = (atomRep hq u b).character) :
    SameLabel c.b.full p q := by
  rw [← stock_pos hp hq,stock_support _ hq u]
  refine ⟨b,?_⟩
  rw [hom_symm,stock_support _ hp u]
  exact ⟨a,(simple_pos (atom_simple hq u b) (atom_simple hp u a)).mpr he.symm⟩

theorem forget_tag (h : tag c.b.full a p = tag c.b.full b q) : SameLabel c.b.full p q := by
  cases hf : c.b.full <;> simp [SameLabel,tag,hf] at h ⊢
  · exact h.1
  · exact h

theorem split_unique (he : SameLabel c.b.full p q) (hs : Split c p) : p = q := by
  rw [SameLabel,ite_eq_right (by simp [hs.1]),same_unordered] at he
  rcases he with he | he
  · exact he
  · have hd : p = p.swap := Prod.ext hs.2.1 hs.2.1.symm
    exact hd.trans ((congrArg Prod.swap he).trans (Prod.swap_swap q))

/-- The full character comparison, including both presentations of an
unordered pair, both oriented halves, and the rank zero convention. -/
theorem atom_iff (hp : Ranked c p) (hq : Ranked c q) (u : Bool) (a b : Branch) :
    (atomRep hp u a).character = (atomRep hq u b).character ↔
      tag c.b.full a p = tag c.b.full b q := by
  by_cases hs : SameLabel c.b.full p q
  · have ht := (tag_eq _ b _ _).mpr hs
    rw [← ht,tag_change]
    by_cases hd : Split c p
    · have he := split_unique hs hd
      subst q
      exact ⟨fun h _ ↦ atom_separate hp hd u h,fun h ↦ by rw [h hd]⟩
    · have hn : ¬Split c q := by
        intro hq'
        have he := split_unique ((tag_eq _ b _ _).mp ht.symm) hq'
        exact hd (he ▸ hq')
      rw [atom_ordinary hp hd,atom_ordinary hq hn,
        ← simple_pos (stock_simple hp hd) (stock_simple hq hn),stock_pos]
      exact iff_of_true hs (fun h ↦ (hd h).elim)
  exact iff_of_false (mt (atom_same hp hq u) hs) (mt forget_tag hs)

theorem atom_pair (hp : Ranked c p) (hq : Ranked c q) (u : Bool) (a b : Branch) :
    0 < finrank ℂ ((atomRep hp u a).IntertwiningMap (atomRep hq u b)) ↔
      tag c.b.full a p = tag c.b.full b q :=
  (simple_pos (atom_simple hp u a) (atom_simple hq u b)).trans (atom_iff hp hq u a b)

end BMSZ.Counting.Continuation
