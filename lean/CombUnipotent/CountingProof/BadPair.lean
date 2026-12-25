import CombUnipotent.CountingProof.BadLayers

/-!
# Bad bipartitions and the single strip of Counting Lemma 9.2

The two diagrams of (8.6) and (8.7) have column lengths ⌈h/2⌉ and
⌊h/2⌋ for a column of height h in the transposed type A diagram.
-/

namespace BMSZ.Counting.Bad
open Analysis (Kind)
open Orbit TypeA

variable {μ : YoungDiagram} {s : Kind} {c d : Bool} {j : ℕ}

/-- Restrict a diagram to smaller, weakly decreasing column heights. -/
def cut (μ : YoungDiagram) (k : ℕ → ℕ) (hk : Antitone k) : YoungDiagram where
  cells := μ.cells.filter fun a ↦ a.1 < k a.2
  isLowerSet := by
    intro ⟨a,b⟩ ⟨i,j⟩ hle h
    simp only [Finset.mem_coe,Finset.mem_filter,YoungDiagram.mem_cells] at h ⊢
    exact ⟨μ.isLowerSet hle h.1,lt_of_le_of_lt hle.1 (lt_of_lt_of_le h.2 (hk hle.2))⟩

theorem cut_col {k : ℕ → ℕ} (hk : Antitone k) (h : k j ≤ μ.colLen j) :
    (cut μ k hk).colLen j = k j := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen]
  change (i,j) ∈ μ.cells.filter _ ↔ _
  rw [Finset.mem_filter,YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen]
  exact and_iff_right_of_imp fun hi ↦ lt_of_lt_of_le hi h

def half (μ : YoungDiagram) (b : Bool) :=
  cut μ (fun j ↦ (μ.colLen j + b.toNat) / 2)
    (fun _ _ h ↦ Nat.div_le_div_right (Nat.add_le_add_right (μ.colLen_anti _ _ h) _))

@[simp] theorem left_col (μ : YoungDiagram) (j : ℕ) :
    (half μ true).colLen j = (μ.colLen j + 1) / 2 :=
  cut_col _ (by simp; omega)

@[simp] theorem right_col (μ : YoungDiagram) (j : ℕ) :
    (half μ false).colLen j = μ.colLen j / 2 :=
  cut_col _ (by simp; omega)

/-- B and the metaplectic group have odd bad rows. -/
def odd (s : Kind) := !(DualPart.oddRows (root s))
def free (s : Kind) := !(quaternionic s)
def rightC (s : Kind) := (free s && !odd s)

/-- The two independent paintings if only the three printed bullets of
Definition 8.5 are imposed. -/
abbrev Raw (μ : YoungDiagram) (s : Kind) :=
  Ink (half μ true) (odd s) (free s) × Ink (half μ false) (rightC s) false

def Common (t : Raw μ s) : Prop :=
  ∀ i j, ((i,j) ∈ half μ true ∧ t.1.D.paint i j = .dot) ↔
    ((i,j) ∈ half μ false ∧ t.2.D.paint i j = .dot)

/-- As in Definition 2.24(1), the dot sets must agree. -/
abbrev Paint (μ : YoungDiagram) (s : Kind) := {t : Raw μ s // Common t}

theorem common_iff (t : Raw μ s) : Common t ↔ t.1.read.z = t.2.read.z := by
  simp only [Common,← Ink.dot]
  exact ⟨fun h ↦ funext fun j ↦ eq_of_forall_lt_iff fun i ↦ h i j,fun h _ _ ↦ by rw [h]⟩

/-- Height after erasing d. The quaternionic column cannot lose a box. -/
@[ext] structure Keep (μ : YoungDiagram) (d : Bool) where
  v : ℕ → ℕ
  anti : Antitone v
  col : ∀ j, v j ≤ μ.colLen j ∧ μ.colLen j ≤ v j + d.toNat

def keep (t : Paint μ s) : Keep μ (free s) where
  v j := t.val.1.read.u j + (half μ false).colLen j
  anti i j h := Nat.add_le_add (t.val.1.read.downU h) ((half μ false).colLen_anti _ _ h)
  col j := by
    have := t.val.1.read.col j
    simp only [left_col,right_col] at this ⊢
    omega

def Uniform (μ : YoungDiagram) (s : Kind) : Prop :=
  ∀ j, μ.colLen j = 0 ∨ μ.colLen j % 2 = (odd s).toNat

private theorem recover (h : Uniform μ s) (t : Paint μ s) (j : ℕ) :
    t.val.1.read.z j = (keep t).v j / 2 ∧
    t.val.1.read.u j = ((keep t).v j + (odd s).toNat) / 2 ∧
    t.val.2.read.z j = (keep t).v j / 2 ∧ t.val.2.read.u j = (half μ false).colLen j := by
  have hp := t.val.1.read.col j
  have hq := t.val.2.read.col j
  have hz := congrFun ((common_iff _).mp t.property) j
  have he := h j
  simp only [keep,left_col,right_col,Bool.toNat_false] at hp hq ⊢
  rw [← hz] at hq ⊢
  generalize t.val.1.read.z j = z, t.val.1.read.u j = u, t.val.2.read.u j = v at hp hq ⊢
  unfold rightC at hq
  cases ho : odd s <;> cases hf : free s <;> simp [ho,hf] at hp hq he ⊢ <;> omega

private theorem enlarge (h : Uniform μ s) (k : Keep μ (free s)) (j : ℕ) :
    let z := k.v j / 2
    let u := (k.v j + (odd s).toNat) / 2
    (z ≤ u ∧ u ≤ z + (odd s).toNat ∧
     u ≤ (half μ true).colLen j ∧ (half μ true).colLen j ≤ u + (free s).toNat) ∧
    (z ≤ (half μ false).colLen j ∧ (half μ false).colLen j ≤ z + (rightC s).toNat) ∧
    u + (half μ false).colLen j = k.v j := by
  have hk := k.col j
  have he := h j
  simp only [rightC,left_col,right_col]
  have hf : odd s = true → free s = true := by cases s <;> decide
  rcases Bool.eq_false_or_eq_true (odd s) with ho|ho <;>
    rcases Bool.eq_false_or_eq_true (free s) with hd|hd <;> simp [ho,hd] at hk he hf ⊢ <;> omega

def left (h : Uniform μ s) (k : Keep μ (free s)) :
    Levels (half μ true) (odd s) (free s) where
  z j := k.v j / 2
  u j := (k.v j + (odd s).toNat) / 2
  downZ _ _ h := Nat.div_le_div_right (k.anti h)
  downU _ _ h := Nat.div_le_div_right (Nat.add_le_add_right (k.anti h) _)
  col j := (enlarge h k j).1

def right (h : Uniform μ s) (k : Keep μ (free s)) :
    Levels (half μ false) (rightC s) false where
  z j := k.v j / 2
  u := (half μ false).colLen
  downZ _ _ h := Nat.div_le_div_right (k.anti h)
  downU _ _ h := (half μ false).colLen_anti _ _ h
  col j := ⟨(enlarge h k j).2.1.1,(enlarge h k j).2.1.2,le_rfl,le_rfl⟩

def restore (h : Uniform μ s) (k : Keep μ (free s)) : Paint μ s := by
  refine ⟨((left h k).draw,(right h k).draw),(common_iff _).mpr ?_⟩
  rw [Levels.read_draw,Levels.read_draw]
  rfl

theorem restore_keep (h : Uniform μ s) (t : Paint μ s) : restore h (keep t) = t := by
  apply Subtype.ext
  apply Prod.ext
  · have he : t.val.1.read = left h (keep t) :=
      Levels.ext (funext fun j ↦ (recover h t j).1) (funext fun j ↦ (recover h t j).2.1)
    change (left h (keep t)).draw = _
    rw [← he,Ink.draw_read]
  · have he : t.val.2.read = right h (keep t) :=
      Levels.ext (funext fun j ↦ (recover h t j).2.2.1) (funext fun j ↦ (recover h t j).2.2.2)
    change (right h (keep t)).draw = _
    rw [← he,Ink.draw_read]

theorem keep_restore (h : Uniform μ s) (k : Keep μ (free s)) : keep (restore h k) = k := by
  apply Keep.ext
  funext j
  change (left h k).draw.read.u j + _ = k.v j
  rw [Levels.read_draw]
  exact (enlarge h k j).2.2

def keepEquiv (h : Uniform μ s) : Paint μ s ≃ Keep μ (free s) :=
  ⟨keep,restore h,restore_keep h,keep_restore h⟩

end BMSZ.Counting.Bad
