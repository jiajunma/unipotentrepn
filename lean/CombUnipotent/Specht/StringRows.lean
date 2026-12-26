import CombUnipotent.CountingProof.ChamberChoice

/-! # Type A weights as the actual row groups of (7.7) -/

noncomputable section

namespace BMSZ.Counting.Labels
open Equiv SignedPerm Roots OAI.Saxl Finset
open scoped Classical
variable {P Q : YoungDiagram} {n m : ℕ}

open Diagonal Orbit

/-- Interleave positive and negative weights. On either parity class
the resulting indices start at zero without gaps. -/
def index (x : ℤ) := if 0 ≤ x then x.toNat else (-x-1).toNat

theorem index_inj {x y : ℤ} (hp : x % 2 = y % 2) : index x = index y ↔ x = y := by
  unfold index
  split_ifs <;> omega

def reorder (c : ↥P.cells) : ↥P.cells := by
  refine ⟨(index (stringWeight c),c.val.2),?_⟩
  rw [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen]
  have hd : c.val.1 < P.colLen c.val.2 := YoungDiagram.mem_iff_lt_colLen.mp c.prop
  unfold index stringWeight
  split <;> omega

theorem reorder_injective : Function.Injective (reorder (P := P)) := by
  intro c d h
  have he := congrArg (fun z : ↥P.cells ↦ z.val.2) h
  change c.val.2 = d.val.2 at he
  have hp : stringWeight c % 2 = stringWeight d % 2 := by
    simp only [stringWeight,he]
    omega
  have hw := (index_inj hp).mp (congrArg (fun z : ↥P.cells ↦ z.val.1) h)
  simp only [stringWeight,he] at hw
  exact Subtype.ext (Prod.ext (by omega) he)

def rows (t : Tableau n P) : Tableau n P :=
  t.trans (Equiv.ofBijective reorder (Finite.injective_iff_bijective.mp reorder_injective))

def weight (t : Tableau n P) (i : Fin n) := stringWeight (t i)

theorem rows_apply (t : Tableau n P) (i : Fin n) :
    ((rows t) i).val = (index (weight t i),(t i).val.2) := rfl

def fixPerm {I J : Type} (x : I → J) : Subgroup (Perm I) where
  carrier := {g | ∀ i, x (g i) = x i}
  one_mem' := fun _ ↦ rfl
  mul_mem' {g h} hg hh i := (hg (h i)).trans (hh i)
  inv_mem' {g} hg i := by simpa using (hg (g⁻¹ i)).symm

theorem mem_fixPerm {I J : Type} {x : I → J} {g : Perm I} :
    g ∈ fixPerm x ↔ ∀ i, x (g i) = x i := Iff.rfl

theorem perm_spectrum {x : Fin n → ℤ} {p : ℕ} (hx : Coset p x)
    (t : Tableau n P) (he : x = weight t) :
    fixPerm x = columnGroup (transposeTableau (rows t)) := by
  ext g
  change (∀ i, x (g i) = x i) ↔ ∀ i, index (weight t (g i)) = index (weight t i)
  rw [← he]
  exact forall_congr' fun i ↦ (index_inj ((hx _).trans (hx _).symm)).symm

theorem ordered_spectrum {p : ℕ} (t : Tableau n P)
    (h : Coset p (stringWeight (μ := P))) :
    let u := (Tuple.sortDesc (weight t)).trans t
    ordered (weight t) = weight u ∧
      fixPerm (ordered (weight t)) = columnGroup (transposeTableau (rows u)) := by
  refine ⟨rfl,perm_spectrum (p := p) ?_ _ rfl⟩
  intro i
  exact h _

theorem spectrum_split {xs : DualPart} (hs : xs.SortedGE) (N : ℕ) (f : Family)
    (t : Tableau n (diagram (TypeA.other xs (goodBit N f)) (TypeA.other_sorted hs _)))
    (u : Tableau m (diagram (parityRows xs (goodBit N f)) (parityRows_sorted hs _))) :
    Coset (goodBit N f) (weight t) ∧ Coset (1-goodBit N f) (weight u) :=
  ⟨fun i ↦ (eq_6_16 hs N f).1 (t i),fun j ↦ (eq_6_16 hs N f).2 (u j)⟩

end BMSZ.Counting.Labels
