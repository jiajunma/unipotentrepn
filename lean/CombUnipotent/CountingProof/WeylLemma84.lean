import CombUnipotent.CountingProof.WeylDiagramInduction

/-!
# Counting, Lemma 8.4

The full and even factors are built from the two diagrams of (8.9).
The metaplectic complementary label comes from the literal complement
in the set of primitive pairs. The same type D calculation serves both
real and quaternionic rows.
-/

noncomputable section
namespace BMSZ.Counting.Induction
open Representation Wreath SignedPerm
open DualPart DualPart.Weyl BMSZ.Orbit
open scoped Classical

variable {xs : DualPart} {γ : RootType} {w : PPSet}

theorem selected_rank (h : OrbitInput xs γ) (hg : γ = .M ∨ γ = .D)
    (hw : w ∈ selections xs γ) :
    Bad.rank (shapes xs γ w) = Fintype.card (Fin (xs.sum / 2)) := by
  have ht := shapes_dimension h hw
  rw [Fintype.card_fin,Bad.rank]
  rcases hg with rfl|rfl <;>
    simp only [orbitDim,show oddDimension .D = 0 from rfl,show oddDimension .M = 0 from rfl]
      at ht <;> omega

/-- Full signed label attached to the selection. -/
abbrev selectedFull (h : OrbitInput xs γ) (hg : γ = .M ∨ γ = .D) (hw : w ∈ selections xs γ) :=
  ordered (shapes xs γ w) (selected_rank h hg hw)

/-- Label (8.10) with the Cartan convention on the diagonal. -/
abbrev selectedEven (h : OrbitInput xs γ) (hg : γ = .M ∨ γ = .D)
    (hw : w ∈ selections xs γ) (b : Branch) :=
  component (shapes xs γ w) (selected_rank h hg hw) b

private theorem ordered_eq {K : Type} [Fintype K] {p q : Pair}
    {hp : Bad.rank p = Fintype.card K} {hq : Bad.rank q = Fintype.card K}
    (he : p = q) : ordered p hp = ordered q hq := by subst q; rfl

private theorem component_eq {K : Type} [Fintype K] {p q : Pair}
    {hp : Bad.rank p = Fintype.card K} {hq : Bad.rank q = Fintype.card K}
    (he : p = q) (b : Branch) : component p hp b = component q hq b := by subst q; rfl

theorem selected_complement (h : OrbitInput xs .M) (hw : w ∈ selections xs .M) (b : Branch) :
    Nonempty (Representation.Equiv (selectedEven h (.inl rfl) hw b).ρ
      (selectedEven h (.inl rfl) (compl_selected xs w) b).ρ) := by
  have he := component_swap _ (selected_rank h (.inl rfl) hw) b
  rwa [component_eq (hq := selected_rank h (.inl rfl) (compl_selected xs w))
    (complement_swap h.parity w).symm] at he

theorem metaplectic_pair (h : OrbitInput xs .M) (hw : w ∈ selections xs .M) (b : Branch)
    (hp : primitivePairs xs .M ≠ ∅) :
    Nonempty ((ind (even _).subtype (selectedEven h (.inl rfl) hw b).ρ).Equiv
      (Representation.prod (selectedFull h (.inl rfl) hw).ρ
        (selectedFull h (.inl rfl) (compl_selected xs w)).ρ)) := by
  have he := component_pair _ (selected_rank h (.inl rfl) hw) b
    (mt (diagonal_M h.parity hw).mp hp)
  rwa [ordered_eq (hq := selected_rank h (.inl rfl) (compl_selected xs w))
    (complement_swap h.parity w).symm] at he

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The metaplectic formula, valid with any representation in the bad factor. -/
theorem metaplectic (h : OrbitInput xs .M) (hw : w ∈ selections xs .M)
    (b : Branch) (A : Representation ℂ G V) :
    let T := ind ((MonoidHom.id G).prodMap (even _).subtype)
      (outer A (selectedEven h (.inl rfl) hw b).ρ)
    if primitivePairs xs .M = ∅ then
      Nonempty (T.Equiv (outer A (selectedFull h (.inl rfl)
        (Finset.mem_powerset.mpr (Finset.empty_subset _))).ρ))
    else
      Nonempty (T.Equiv (Representation.prod (outer A (selectedFull h (.inl rfl) hw).ρ)
        (outer A (selectedFull h (.inl rfl) (compl_selected xs w)).ρ))) := by
  let a : (ind (MonoidHom.id G) A).Equiv A := full _ A (fun g ↦ ⟨g,rfl⟩)
  dsimp only
  split
  · next hp =>
    have hw0 : w = ∅ := Finset.subset_empty.mp
      (hp ▸ (Finset.mem_powerset.mp hw : w ⊆ primitivePairs xs .M))
    subst w
    obtain ⟨e⟩ := component_diagonal _ (selected_rank h (.inl rfl) hw) b
      ((diagonal_M h.parity hw).mpr hp)
    exact indOuter _ _ _ _ a e
  · next hp =>
    obtain ⟨e⟩ := metaplectic_pair h hw b hp
    exact indOuterProd _ _ _ _ a e

theorem orthogonal_distinct (h : OrbitInput xs .D) (hn : xs.sum / 2 ≠ 0) (w : PPSet) :
    (shapes xs .D w).1 ≠ (shapes xs .D w).2 := by
  have hp : xs ≠ [] := by rintro rfl; exact hn rfl
  have hh := left_higher_D h hp w w
  intro he
  rw [he] at hh
  exact (lt_irrefl _ hh)

/-- The orthogonal formula. The bad group may have any rank, including
zero. At good rank zero the right hand side is the pullback to the product. -/
theorem orthogonal {J : Type} [Fintype J] (h : OrbitInput xs .D) (hw : w ∈ selections xs .D)
    (A : Representation ℂ (even J) V) :
    let K := Fin (xs.sum / 2)
    let T := ind ((even J).subtype.prodMap (even K).subtype)
      (outer A (selectedEven h (.inr rfl) hw .I).ρ)
    let B := ind (even J).subtype A
    let C := (selectedFull h (.inr rfl) hw).ρ
    if xs.sum / 2 = 0 then
      Nonempty (T.Equiv (B.comp (MonoidHom.fst (SignedPerm J) (SignedPerm K))))
    else
      Nonempty (T.Equiv (Representation.prod (outer B C) (outer B (twist parity C)))) := by
  dsimp only
  split
  · next hn =>
    have : IsEmpty (Fin (xs.sum / 2)) := Fintype.card_eq_zero_iff.mp
      ((Fintype.card_fin _).trans hn)
    obtain ⟨e⟩ := component_unit _ (selected_rank h (.inr rfl) hw) .I
    obtain ⟨f⟩ := indOuter (even J).subtype _ A _ (Representation.Equiv.refl (ind (even J).subtype A)) e
    exact ⟨f.trans (outerUnit _ _)⟩
  · next hn =>
    have : Nonempty (Fin (xs.sum / 2)) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨e⟩ := component_twist _ (selected_rank h (.inr rfl) hw) .I
      (orthogonal_distinct h hn w)
    exact indOuterProd (even J).subtype _ A _ (Representation.Equiv.refl (ind (even J).subtype A)) e

variable {s : BMSZ.Analysis.Kind}

theorem bad_size (h : DualOrbit xs (root s)) :
    Bad.rank (Bad.shapes (badDiagram (s := s) h)) = Fintype.card (Fin (nb xs s)) := by
  rw [Fintype.card_fin]
  exact Bad.bad_rank h

/-- The full bad label in (8.8) for the metaplectic group. -/
abbrev badM (h : DualOrbit xs .M) := ordered _ (bad_size (s := .M) h)

/-- The Cartan-oriented bad label in (8.8), for either possible branch. -/
abbrev badD (s : BMSZ.Analysis.Kind) (h : DualOrbit xs (root s)) (i : Branch) :=
  component _ (bad_size (s := s) h) i

theorem good_D (hs : s = .D ∨ s = .Dstar) (h : DualOrbit xs (root s)) :
    OrbitInput (good xs s) .D := by
  rcases hs with rfl|rfl <;> exact h.good

/-- Counting, Lemma 8.4, first display, with both labels from the input orbit. -/
theorem lemma_8_4_M (h : DualOrbit xs .M) (hw : w ∈ selections (good xs .M) .M)
    (b : Branch) :
    let g : OrbitInput (good xs .M) .M := h.good
    let A := (badM h).ρ
    let T := ind ((MonoidHom.id (SignedPerm (Fin (nb xs .M)))).prodMap (even _).subtype)
      (outer A (selectedEven g (.inl rfl) hw b).ρ)
    if primitivePairs (good xs .M) .M = ∅ then
      Nonempty (T.Equiv (outer A (selectedFull g (.inl rfl)
        (Finset.mem_powerset.mpr (Finset.empty_subset _))).ρ))
    else
      Nonempty (T.Equiv (Representation.prod (outer A (selectedFull g (.inl rfl) hw).ρ)
        (outer A (selectedFull g (.inl rfl) (compl_selected (good xs .M) w)).ρ))) :=
  metaplectic h.good hw b (badM h).ρ

/-- Counting, Lemma 8.4, second display for D and D*. The first alternative
uses the projection to the bad factor to compare actions of the same group. -/
theorem lemma_8_4_D (hs : s = .D ∨ s = .Dstar) (h : DualOrbit xs (root s))
    (hw : w ∈ selections (good xs s) .D) (b : Branch) :
    let g := good_D hs h
    let J := Fin (nb xs s)
    let K := Fin ((good xs s).sum / 2)
    let A := (badD s h b).ρ
    let T := ind ((even J).subtype.prodMap (even K).subtype)
      (outer A (selectedEven g (.inr rfl) hw .I).ρ)
    let B := ind (even J).subtype A
    let C := (selectedFull g (.inr rfl) hw).ρ
    if (good xs s).sum / 2 = 0 then
      Nonempty (T.Equiv (B.comp (MonoidHom.fst (SignedPerm J) (SignedPerm K))))
    else
      Nonempty (T.Equiv (Representation.prod (outer B C) (outer B (twist parity C)))) :=
  orthogonal (good_D hs h) hw (badD s h b).ρ

end BMSZ.Counting.Induction
