import CombUnipotent.Specht.PairingCore

/-! # The real factor of Proposition 7.4 from branching multiplicities -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open TypeA

abbrev Pair := YoungDiagram × YoungDiagram

def realWeight (P : YoungDiagram) (T : Pair) : ℕ :=
  coreDim true T.1 * rowDim T.1 T.2 * rowDim T.2 P

abbrev RealTerms (P : YoungDiagram) := Σ T : Pair, Fin (realWeight P T)

theorem real_pos (T : Pair) : 0 < realWeight P T ↔
    ((∀ j, T.1.colLen j % 2 = 0) ∧ Horizontal T.1 T.2) ∧ Horizontal T.2 P := by
  simp only [realWeight,core_cols,row_dim]
  split_ifs <;> simp_all

def ofReal (a : AR P) : Pair := (a.core,a.erase.val)

theorem real_one (a : AR P) : realWeight P (ofReal a) = 1 := by
  have h : Horizontal a.core a.erase.val := by
    intro j
    rw [a.core_col]
    omega
  have he : ∀ j, a.core.colLen j % 2 = 0 := by intro j; rw [a.core_col]; omega
  have hs : Horizontal a.erase.val P := a.erase.property
  simp [realWeight,ofReal,core_cols,row_dim,he,h,hs]

def readReal (x : RealTerms P) : AR P :=
  (realStrip P).symm ⟨x.1.2,((real_pos x.1).mp (Nat.zero_lt_of_lt x.2.isLt)).2⟩

theorem read_erase (x : RealTerms P) : (readReal x).erase.val = x.1.2 :=
  congrArg Subtype.val ((realStrip P).apply_symm_apply _)

theorem read_core (x : RealTerms P) : (readReal x).core = x.1.1 := by
  have h := (real_pos x.1).mp (Nat.zero_lt_of_lt x.2.isLt)
  ext ⟨i,j⟩
  simp only [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,AR.core_col,read_erase]
  have := h.1.1 j
  have := h.1.2 j
  omega

def realIndex (a : AR P) : RealTerms P := ⟨ofReal a,⟨0,by rw [real_one]; decide⟩⟩

theorem real_ext (x y : RealTerms P) (he : x.1 = y.1) : x = y := by
  have hx : realWeight P x.1 = 1 := by
    have hm := real_one (readReal x)
    rwa [ofReal,read_erase,read_core] at hm
  obtain ⟨T,i⟩ := x
  obtain ⟨U,j⟩ := y
  change T = U at he
  subst U
  change realWeight P T = 1 at hx
  exact congrArg (Sigma.mk T) (Fin.ext (by omega))

/-- The intermediate diagrams are reconstructed uniquely by erasing d and
then rounding each column down to its even part. -/
def realTermsEquiv (P : YoungDiagram) : RealTerms P ≃ AR P where
  toFun := readReal
  invFun := realIndex
  left_inv x := real_ext _ _ (Prod.ext (read_core x) (read_erase x))
  right_inv a := (realStrip P).injective (Subtype.ext (read_erase (realIndex a)))

instance (P : YoungDiagram) : Finite (RealTerms P) := Finite.of_equiv _ (realTermsEquiv P).symm

end BMSZ.Counting.Matching
