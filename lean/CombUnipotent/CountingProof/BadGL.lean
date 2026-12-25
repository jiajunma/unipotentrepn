import CombUnipotent.CountingProof.BadPair

/-! # From bad parity to GL, Counting (9.2) and Lemma 9.2 -/

namespace BMSZ.Counting.Bad
open Analysis (Kind)
open Orbit TypeA

variable {μ : YoungDiagram} {s : Kind} {d : Bool} {xs : DualPart}

/-- Restore the GL diagram before the final d-strip. -/
def strip (k : Keep μ d) : Strip μ :=
  ⟨cut μ k.v k.anti,fun j ↦ by
    rw [cut_col k.anti (k.col j).1]
    have := k.col j
    have hd : d.toNat ≤ 1 := by cases d <;> decide
    omega⟩

@[simp] theorem strip_col (k : Keep μ d) (j : ℕ) :
    (strip k).val.colLen j = k.v j := cut_col k.anti (k.col j).1

def stripEquiv (hd : d = true) : Keep μ d ≃ Strip μ where
  toFun := strip
  invFun a :=
    ⟨a.val.colLen,fun _ _ h ↦ a.val.colLen_anti _ _ h,by rw [hd]; exact a.property⟩
  left_inv k := Keep.ext (funext (strip_col k))
  right_inv a := by
    apply Subtype.ext
    ext ⟨i,j⟩
    simp [YoungDiagram.mem_iff_lt_colLen]

def realEquiv (h : Uniform μ s) (hf : free s = true) : Paint μ s ≃ AR μ :=
  ((keepEquiv h).trans (stripEquiv hf)).trans (realStrip μ).symm

/-- The character condition on the actual two bottom cells in Lemma 9.2. -/
theorem bottom_iff (h : Uniform μ s) (hf : free s = true) (t : Paint μ s) (j : ℕ) :
    t.val.1.D.paint ((half μ true).colLen j - 1) j = .d ↔
      (realEquiv h hf t).val.paint (μ.colLen j - 1) j = .d := by
  have ha := (realEquiv h hf t).sign_iff j
  rw [AR.sign,decide_eq_true_eq] at ha
  rw [Ink.bottom,ha]
  change _ ↔ (strip (keep t)).paint.erase.val.colLen j < μ.colLen j
  rw [Strip.erase_paint,strip_col]
  simp only [keep,left_col,right_col]
  omega

theorem uniform_even (h : Uniform μ s) (hf : free s = false) :
    ∀ j, μ.colLen j % 2 = 0 := by
  have ho : odd s = false := by cases s <;> first | rfl | contradiction
  intro j
  rcases h j with he|he
  · rw [he]
  · rw [he,ho]; rfl

/-- In the quaternionic case both sets of paintings are singletons. -/
noncomputable def quatEquiv (h : Uniform μ s) (hf : free s = false) : Paint μ s ≃ AH μ := by
  have ha := (quaternionic_iff μ).mpr (uniform_even h hf)
  have hk : Nonempty (Keep μ (free s)) :=
    ⟨⟨μ.colLen,fun _ _ h ↦ μ.colLen_anti _ _ h,fun j ↦ ⟨le_rfl,Nat.le_add_right _ _⟩⟩⟩
  refine (keepEquiv h).trans ⟨fun _ ↦ ha.some,fun _ ↦ hk.some,?_,fun _ ↦ Subsingleton.elim _ _⟩
  intro k
  apply Keep.ext
  funext j
  have := k.col j
  have := hk.some.col j
  simp only [hf,Bool.toNat_false] at *
  omega

def PAP (μ : YoungDiagram) (s : Kind) : Type :=
  if free s then AR μ else AH μ

instance : Finite (PAP μ s) := by unfold PAP; split <;> infer_instance

noncomputable def glEquiv (h : Uniform μ s) : Paint μ s ≃ PAP μ s := by
  unfold PAP
  split
  · next hf => exact realEquiv h hf
  · next hf => exact quatEquiv h (Bool.eq_false_iff.mpr hf)

/-- The bad part before transposition is given by its nonzero rows. -/
def Valid (xs : DualPart) (s : Kind) : Prop :=
  ∀ x ∈ xs, x%2 = (odd s).toNat

theorem valid_gl (h : DualOrbit xs (root s)) : Valid (glColumns xs (root s)) s := by
  intro x hx
  rw [(h.gl x hx).2]
  cases s <;> rfl

theorem uniform (hs : xs.SortedGE) (h : Valid xs s) :
    Uniform (diagram xs hs) s := by
  intro j
  rw [column_diagram,List.getD_eq_getElem?_getD]
  by_cases hj : j < xs.length
  · right
    simpa [List.getElem?_eq_getElem hj] using h xs[j] (List.getElem_mem hj)
  simp [List.getElem?_eq_none (le_of_not_gt hj)]

def glCount (xs : DualPart) (s : Kind) : ℕ :=
  if free s then ∏ i ∈ Finset.range (first xs), (xs.count (i+1) + 1) else 1

theorem card_GL (hs : xs.SortedGE) (h : Valid xs s) :
    Nat.card (PAP (diagram xs hs) s) = glCount xs s := by
  unfold PAP glCount
  split
  · exact eq_7_8 hs le_rfl
  · next hf =>
    rw [eq_7_9,ite_eq_left]
    exact (even_rows hs).mp (uniform_even (uniform hs h) (Bool.eq_false_iff.mpr hf))

theorem lemma_9_2 (hs : xs.SortedGE) (h : Valid xs s) :
    Nat.card (Paint (diagram xs hs) s) = Nat.card (PAP (diagram xs hs) s) ∧
    Nat.card (PAP (diagram xs hs) s) = glCount xs s :=
  ⟨Nat.card_congr (glEquiv (uniform hs h)),card_GL hs h⟩

end BMSZ.Counting.Bad
