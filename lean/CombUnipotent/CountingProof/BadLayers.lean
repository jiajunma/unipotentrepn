import CombUnipotent.CountingProof.AGeneralLinear
import CombUnipotent.CountingProof.FixedCount

/-!
# The two alphabets of Counting Definition 8.5

A painting with no s and r has two nontrivial lower sets. They record
the dots and the boxes left after deleting d. Both are needed even
when one of the colours is forbidden.
-/

namespace BMSZ.Counting.Bad
open LayerCuts PBP.Redistribute

variable {μ : YoungDiagram} {c d : Bool} {i j : ℕ}

/-- A single painted diagram of Definition 2.8 with the indicated alphabet. -/
@[ext] structure Ink (μ : YoungDiagram) (c d : Bool) where
  D : PaintedYoungDiagram
  shape : D.shape = μ
  mono : D.layerMonotone
  letters : ∀ i j, D.paint i j = .dot ∨ D.paint i j = .c ∧ c ∨ D.paint i j = .d ∧ d
  onlyC : OneColumn D .c
  onlyD : OneColumn D .d

@[ext] structure Levels (μ : YoungDiagram) (c d : Bool) where
  z : ℕ → ℕ
  u : ℕ → ℕ
  downZ : Antitone z
  downU : Antitone u
  col : ∀ j, z j ≤ u j ∧ u j ≤ z j + c.toNat ∧
    u j ≤ μ.colLen j ∧ μ.colLen j ≤ u j + d.toNat

namespace Ink
variable (a : Ink μ c d)

theorem valid : (Cuts.read a.D a.mono).Valid a.D.shape.colLen := by
  apply Cuts.read_valid a.mono _ _ a.onlyC a.onlyD
  all_goals
    intro i j k h
    rcases a.letters i j with he|⟨he,_⟩|⟨he,_⟩ <;> simp [he] at h

theorem layers : (Cuts.read a.D a.mono).t = (Cuts.read a.D a.mono).z ∧
    (Cuts.read a.D a.mono).r = (Cuts.read a.D a.mono).z := by
  constructor <;> funext j <;> apply eq_of_forall_lt_iff <;> intro i
  · rw [Cuts.read_t,Cuts.read_z]
    rcases a.letters i j with he|⟨he,_⟩|⟨he,_⟩ <;> simp [he,DRCSymbol.layerOrd]
  · rw [Cuts.read_le_r,Cuts.read_z]
    rcases a.letters i j with he|⟨he,_⟩|⟨he,_⟩ <;> simp [he,DRCSymbol.layerOrd]

def read : Levels μ c d where
  z := (Cuts.read a.D a.mono).z
  u := (Cuts.read a.D a.mono).c
  downZ := fun _ _ h ↦ (Cuts.layer a.D a.mono 0).colLen_anti _ _ h
  downU := fun _ _ h ↦ (Cuts.layer a.D a.mono 3).colLen_anti _ _ h
  col j := by
    have hv := a.valid.col j
    rw [a.layers.2,a.shape] at hv
    refine ⟨hv.2.2.1,?_,hv.2.2.2.1,?_⟩
    · cases c
      · by_contra! hn
        have hh := (Cuts.read_c (hm := a.mono)).mpr
          ⟨(a.layers.2 ▸ le_rfl : (Cuts.read a.D a.mono).r j ≤ (Cuts.read a.D a.mono).z j),hn⟩
        have ha := a.letters ((Cuts.read a.D a.mono).z j) j
        simp [hh] at ha
      · exact hv.2.2.2.2.1
    · cases d
      · by_contra! hn
        rw [← show a.D.shape.colLen j = μ.colLen j by rw [a.shape]] at hn
        have hh := (Cuts.read_d (hm := a.mono)).mpr ⟨le_rfl,hn⟩
        have ha := a.letters ((Cuts.read a.D a.mono).c j) j
        simp [hh] at ha
      · exact hv.2.2.2.2.2

theorem bottom : a.D.paint (μ.colLen j - 1) j = .d ↔ a.read.u j < μ.colLen j := by
  rw [Cuts.read_d (hm := a.mono),a.shape]
  change a.read.u j ≤ _ ∧ _ ↔ _
  omega

theorem dot : i < a.read.z j ↔ (i,j) ∈ μ ∧ a.D.paint i j = .dot := by
  change i < (Cuts.read a.D a.mono).z j ↔ _
  rw [Cuts.read_z,a.shape]

end Ink

namespace Levels
variable (a : Levels μ c d)

def cuts : Cuts := ⟨a.z,a.z,a.z,a.u⟩

theorem valid : a.cuts.Valid μ.colLen where
  col j := by
    have := a.col j
    dsimp only [cuts]
    cases c <;> cases d <;> simp only [Bool.toNat_false,Bool.toNat_true] at this <;> omega
  next j := ⟨a.downZ (Nat.le_succ _),a.downZ (Nat.le_succ _),a.downU (Nat.le_succ _)⟩

def draw : Ink μ c d where
  D := a.cuts.draw μ
  shape := rfl
  mono := Cuts.draw_mono a.valid
  letters i j := by
    have hc := a.col j
    by_cases hi : i < μ.colLen j
    · rw [Cuts.draw_mem hi]
      by_cases hz : i < a.z j
      · simp [cuts,Cuts.symbol,hz]
      by_cases hu : i < a.u j
      · have hc : c = true := by cases c <;> simp_all; omega
        simp [cuts,Cuts.symbol,hz,hu,hc]
      · have hd : d = true := by cases d <;> simp_all; omega
        simp [cuts,Cuts.symbol,hz,hu,hd]
    · exact Or.inl ((a.cuts.draw μ).paint_outside i j (mt YoungDiagram.mem_iff_lt_colLen.mp hi))
  onlyC := a.valid.unique_cols.1
  onlyD := a.valid.unique_cols.2

@[simp] theorem read_draw : a.draw.read = a := by
  have := Cuts.read_draw a.valid a.draw.mono
  exact Levels.ext (congrArg Cuts.z this) (congrArg Cuts.c this)

end Levels

@[simp] theorem Ink.draw_read (a : Ink μ c d) : a.read.draw = a := by
  have he : (Cuts.read a.D a.mono) = a.read.cuts :=
    Cuts.ext rfl a.layers.1 a.layers.2 rfl
  apply Ink.ext
  change a.read.cuts.draw μ = a.D
  rw [← he]
  exact (congrArg (Cuts.read a.D a.mono).draw a.shape.symm).trans (Cuts.draw_read _ _)

def inkEquiv (μ : YoungDiagram) (c d : Bool) : Ink μ c d ≃ Levels μ c d :=
  ⟨Ink.read,Levels.draw,Ink.draw_read,Levels.read_draw⟩

end BMSZ.Counting.Bad
