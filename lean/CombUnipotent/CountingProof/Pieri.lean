import CombUnipotent.CountingProof.WeylLifts

/-!
# The Pieri chains underlying Counting (8.16)

A column factor adds a vertical strip and a row factor adds a
horizontal strip. The four intermediate diagrams are kept explicitly.
-/

namespace BMSZ.Counting.Pieri
open LayerCuts

variable {P Q : YoungDiagram}

def Horizontal (P Q : YoungDiagram) : Prop :=
  ∀ j, P.colLen j ≤ Q.colLen j ∧ Q.colLen j ≤ P.colLen j + 1

def Vertical (P Q : YoungDiagram) : Prop :=
  ∀ i, P.rowLen i ≤ Q.rowLen i ∧ Q.rowLen i ≤ P.rowLen i + 1

theorem vertical_iff :
    Vertical P Q ↔ ∀ j, Q.colLen (j+1) ≤ P.colLen j ∧ P.colLen j ≤ Q.colLen j := by
  simpa [Vertical] using (TypeA.strip_iff (ν := P.transpose) (μ := Q.transpose))

/-- A succession of two column factors and two row factors. -/
@[ext] structure Chain (P : YoungDiagram) where
  dot : YoungDiagram
  s : YoungDiagram
  r : YoungDiagram
  c : YoungDiagram
  addS : Vertical dot s
  addR : Vertical s r
  addC : Horizontal r c
  addD : Horizontal c P

namespace Chain

variable (T : Chain P)

def read : Cuts := ⟨T.dot.colLen,T.s.colLen,T.r.colLen,T.c.colLen⟩

theorem valid : T.read.Valid P.colLen where
  col j := ⟨(vertical_iff.mp T.addS j).2,(vertical_iff.mp T.addR j).2,(T.addC j).1,
    (T.addD j).1,(T.addC j).2,(T.addD j).2⟩
  next j := ⟨(vertical_iff.mp T.addS j).1,(vertical_iff.mp T.addR j).1,
    T.c.colLen_anti _ _ (Nat.le_succ j)⟩

/-- If a letter does not occur on this side, the corresponding
Pieri step must be the identity. -/
def Allows (accept : DRCSymbol → Prop) : Prop :=
  (¬accept .s → T.s = T.dot) ∧ (¬accept .r → T.r = T.s) ∧
  (¬accept .c → T.c = T.r) ∧ (¬accept .d → P = T.c)

theorem col_inj : Function.Injective YoungDiagram.colLen := by
  intro P Q he
  ext ⟨i,j⟩
  simp [YoungDiagram.mem_iff_lt_colLen,he]

theorem allows_iff (f : DRCSymbol → Prop) :
    T.Allows f ↔
    (¬f .s → T.read.t = T.read.z) ∧ (¬f .r → T.read.r = T.read.t) ∧
    (¬f .c → T.read.c = T.read.r) ∧ (¬f .d → P.colLen = T.read.c) := by
  simp only [Allows,read,col_inj.eq_iff]

theorem read_inj : Function.Injective (read (P := P)) := by
  intro a b he
  exact Chain.ext (col_inj (congrArg Cuts.z he)) (col_inj (congrArg Cuts.t he))
    (col_inj (congrArg Cuts.r he)) (col_inj (congrArg Cuts.c he))

end Chain

namespace Build
variable {A : Cuts} (h : A.Valid P.colLen)
include h

theorem antiZ : Antitone A.z := antitone_nat_of_succ_le fun j ↦
  (h.col (j+1)).1.trans (h.next j).1

theorem antiS : Antitone A.t := antitone_nat_of_succ_le fun j ↦
  (h.next j).1.trans (h.col j).1

theorem antiR : Antitone A.r := antitone_nat_of_succ_le fun j ↦
  (h.next j).2.1.trans (h.col j).2.1

theorem antiC : Antitone A.c := antitone_nat_of_succ_le fun j ↦ (h.next j).2.2

theorem dot_col (j : ℕ) : (Bad.cut P A.z (antiZ h)).colLen j = A.z j :=
  Bad.cut_col _ (by have := h.col j; omega)

theorem s_col (j : ℕ) : (Bad.cut P A.t (antiS h)).colLen j = A.t j :=
  Bad.cut_col _ (by have := h.col j; omega)

theorem r_col (j : ℕ) : (Bad.cut P A.r (antiR h)).colLen j = A.r j :=
  Bad.cut_col _ (by have := h.col j; omega)

theorem c_col (j : ℕ) : (Bad.cut P A.c (antiC h)).colLen j = A.c j :=
  Bad.cut_col _ (h.col j).2.2.2.1

def chain : Chain P where
  dot := Bad.cut P A.z (antiZ h)
  s := Bad.cut P A.t (antiS h)
  r := Bad.cut P A.r (antiR h)
  c := Bad.cut P A.c (antiC h)
  addS := vertical_iff.mpr fun j ↦ by
    rw [dot_col h,s_col h,s_col h]
    exact ⟨(h.next j).1,(h.col j).1⟩
  addR := vertical_iff.mpr fun j ↦ by
    rw [s_col h,r_col h,r_col h]
    exact ⟨(h.next j).2.1,(h.col j).2.1⟩
  addC j := by
    rw [r_col h,c_col h]
    exact ⟨(h.col j).2.2.1,(h.col j).2.2.2.2.1⟩
  addD j := by
    rw [c_col h]
    exact ⟨(h.col j).2.2.2.1,(h.col j).2.2.2.2.2⟩

@[simp] theorem read_chain : (chain h).read = A :=
  Cuts.ext (funext (dot_col h)) (funext (s_col h)) (funext (r_col h)) (funext (c_col h))

end Build

def chainEquiv (P : YoungDiagram) : Chain P ≃ {A : Cuts // A.Valid P.colLen} where
  toFun t := ⟨t.read,t.valid⟩
  invFun a := Build.chain a.prop
  left_inv t := Chain.read_inj (Build.read_chain t.valid)
  right_inv a := Subtype.ext (Build.read_chain a.prop)

/-- The same base diagram labels both factors in the first two lines of (8.16). -/
@[ext] structure Path (P Q : YoungDiagram) (f g : DRCSymbol → Prop) where
  left : Chain P
  right : Chain Q
  base : left.dot = right.dot
  leftOK : left.Allows f
  rightOK : right.Allows g

abbrev Ordinary (γ : RootType) (P Q : YoungDiagram) :=
  Path P Q (DRCSymbol.allowed γ .L) (DRCSymbol.allowed γ .R)

def toTable {γ : RootType} (w : Ordinary γ P Q) : Table γ P Q where
  left := w.left.read
  right := w.right.read
  validP := w.left.valid
  validQ := w.right.valid
  allowedP := (w.left.allows_iff _).mp w.leftOK
  allowedQ := (w.right.allows_iff _).mp w.rightOK
  same := congrArg YoungDiagram.colLen w.base

def fromTable {γ : RootType} (t : Table γ P Q) : Ordinary γ P Q where
  left := Build.chain t.validP
  right := Build.chain t.validQ
  base := by
    apply Chain.col_inj
    change (Build.chain t.validP).read.z = (Build.chain t.validQ).read.z
    rw [Build.read_chain,Build.read_chain,t.same]
  leftOK := by
    rw [Chain.allows_iff,Build.read_chain]
    exact t.allowedP
  rightOK := by
    rw [Chain.allows_iff,Build.read_chain]
    exact t.allowedQ

def paths (γ : RootType) (P Q : YoungDiagram) : Table γ P Q ≃ Ordinary γ P Q where
  toFun := fromTable
  invFun := toTable
  left_inv t := Table.ext (Build.read_chain t.validP) (Build.read_chain t.validQ)
  right_inv t := Path.ext (Chain.read_inj (Build.read_chain t.left.valid))
    (Chain.read_inj (Build.read_chain t.right.valid))

def ordinaryEquiv (γ : RootType) (P Q : YoungDiagram) :
    PBPSet γ P Q ≃ Ordinary γ P Q :=
  (tableEquiv _ _ _).trans (paths _ _ _)

end BMSZ.Counting.Pieri
