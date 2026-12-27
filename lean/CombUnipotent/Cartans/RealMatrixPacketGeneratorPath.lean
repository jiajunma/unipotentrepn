import CombUnipotent.Cartans.RealMatrixPacketGeneratorTrace

/-! # Reading stabilizer signs from words in cross-group generators -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (σ : Representation ℂ T.ambient V)
  (b : Basis T.Space ℂ V) (r : T.C → ℕ)

/-- A word acts from right to left. Every factor is an entry of a generator matrix. -/
def wordValue : List T.ambient → T.Space → ℂ
  | [], _ => 1
  | g :: w, x => T.leading σ b g (T.shift w.prod x) * wordValue w x

theorem triangular_word {S : Set T.ambient} (hl : ∀ g ∈ S, T.TriangularAt σ b r g)
    (w : List T.ambient) (hw : ∀ g ∈ w, g ∈ S) : T.TriangularAt σ b r w.prod := by
  induction w with
  | nil => exact T.triangular_one σ b r
  | cons g w ih =>
    rw [List.prod_cons]
    exact T.triangular_mul σ b r (hl _ (hw _ (by simp))) (ih fun a ha ↦ hw a (by simp [ha]))

theorem word_value {S : Set T.ambient} (hl : ∀ g ∈ S, T.TriangularAt σ b r g)
    (w : List T.ambient) (hw : ∀ g ∈ w, g ∈ S) (x : T.Space) :
    T.wordValue σ b w x = T.leading σ b w.prod x := by
  induction w with
  | nil => exact (T.leading_one σ b x).symm
  | cons g w ih =>
    have hg := hl g (hw _ (by simp))
    have hs : ∀ a ∈ w, a ∈ S := fun a ha ↦ hw a (by simp [ha])
    rw [wordValue, List.prod_cons, ih hs]
    unfold leading
    rw [shift_mul]
    exact (T.entry_mul σ b r hg (T.triangular_word σ b r hl w hs)
      (x := x) (z := T.shift g (T.shift w.prod x)) le_rfl).symm

/-- Data read from the matrices of the given generators. For each stabilizer
generator just one returning word is needed. -/
structure WordRules where
  steps : Set T.ambient
  generates : Subgroup.closure steps = ⊤
  lower : ∀ g ∈ steps, T.TriangularAt σ b r g
  tests (i : T.C) : Set (T.stab i)
  covers (i : T.C) : Subgroup.closure (tests i) = ⊤
  signs (i : T.C) (k : T.stab i) : k ∈ tests i →
    ∃ w : List T.ambient, (∀ g ∈ w, g ∈ steps) ∧ w.prod = k.val ∧
      T.wordValue σ b w (T.start i) = T.sign i k

variable {T σ b r} (D : T.WordRules σ b r)

def WordRules.generators : T.GeneratorRules σ b r where
  steps := D.steps
  generates := D.generates
  lower := D.lower
  tests := D.tests
  covers := D.covers
  diagonal i k h := by
    obtain ⟨w,hw,he,hv⟩ := D.signs i k h
    rwa [T.word_value σ b r D.lower w hw, he, leading, shift_base] at hv

include D in
theorem WordRules.decomposition : T.InducedDecomposition σ :=
  D.generators.decomposition

end BMSZ.Counting.Cartans.OrbitTable
