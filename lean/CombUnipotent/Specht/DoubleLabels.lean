import CombUnipotent.Specht.DoubleDiagram

/-! # The actual diagonal input from (8.6)–(8.9), including the metaplectic case -/

noncomputable section

namespace BMSZ.Counting.Diagonal
open Equiv SignedPerm Paired OAI.Saxl Finset
open scoped Classical
variable {n : ℕ} {P : YoungDiagram} (t : Tableau n P)

open Orbit DualPart

variable {xs : DualPart} {s : Analysis.Kind}

theorem bad_halves (h : DualOrbit xs (root s)) (ho : Bad.odd s = false) :
    Halves (badDiagram h) (Bad.shapes (badDiagram h)).1 := by
  let μ := badDiagram h
  have he : Bad.Uniform μ s := Bad.uniform h.gl_sorted (Bad.valid_gl h)
  intro j
  change μ.colLen j = 2 * (Bad.half μ true).colLen j
  rw [Bad.left_col]
  rcases he j with h|h
  · omega
  · rw [ho] at h
    change μ.colLen j % 2 = 0 at h
    omega

/-- Keep one column from each consecutive pair. -/
def single (δ : YoungDiagram) := Bad.cut δ (fun j ↦ δ.colLen (2*j))
  fun _ _ h ↦ δ.colLen_anti _ _ (by omega)

theorem single_len (δ : YoungDiagram) (j : ℕ) :
    (single δ).colLen j = δ.colLen (2*j) :=
  Bad.cut_col _ (δ.colLen_anti _ _ (by omega))

theorem meta_repeat (h : OrbitInput xs .M) (hp : primitivePairs xs .M = ∅) :
    Repeated (single (diagram xs h.sorted)) (diagram xs h.sorted) := by
  intro j b hb
  rw [single_len]
  have hx := mem_primitivePairs_of_goodParity h.parity j
  have hl := row_le xs (Nat.le_succ (RootType.M.pairStart j))
  have hc : DualPart.row xs (RootType.M.pairStart j) =
      DualPart.row xs (RootType.M.pairStart j+1) := by
    simp [hp,oddRows] at hx
    exact le_antisymm hx hl
  simp only [RootType.pairStart,DualPart.row,h.regular,Nat.add_sub_cancel] at hc
  interval_cases b
  · rfl
  · rw [column_diagram,column_diagram,hc]

theorem meta_halves (h : OrbitInput xs .M) :
    Halves (single (diagram xs h.sorted)) (shapes xs .M ∅).1 := by
  intro j
  have he := (Prod.mk.inj (shapes_pair xs .M ∅ j)).1
  simp [leftSlot,RootType.pairStart,DualPart.row,h.regular] at he
  rw [single_len,column_diagram,he]
  have hq : xs.getD (2*j) 0 % 2 = 0 := by
    rw [List.getD_eq_getElem?_getD]
    cases hv : xs[2*j]? with
    | none => rfl
    | some a => exact h.row_mod _ (List.mem_of_getElem? hv)
  simp only [List.getD_eq_getElem?_getD] at hq ⊢
  omega

theorem bad_spectrum (h : DualOrbit xs (root s)) (ho : Bad.odd s = false)
    (t : Tableau n (Bad.shapes (badDiagram h)).1) (e : Letters n → Bool) :
    let δ := diagram (glRaw [] (bad xs s)) (glRaw_sorted _ _)
    ∃ f : (Letters n × Bool) ≃ ↥δ.cells, ∀ a b,
      stringWeight (f (a,b)) = if b then -signed t (bad_halves h ho) e a
        else signed t (bad_halves h ho) e a :=
  full_weight t _ (repeated_all h.gl_sorted) e

theorem meta_spectrum (h : OrbitInput xs .M) (hp : primitivePairs xs .M = ∅)
    (t : Tableau n (shapes xs .M ∅).1) :
    ∃ f : (Letters n × Bool) ≃ ↥(diagram xs h.sorted).cells, ∀ a b,
      stringWeight (f (a,b)) = if b then -signed t (meta_halves h) (fun _ ↦ false) a
        else signed t (meta_halves h) (fun _ ↦ false) a :=
  full_weight t _ (meta_repeat h hp) _

end BMSZ.Counting.Diagonal
