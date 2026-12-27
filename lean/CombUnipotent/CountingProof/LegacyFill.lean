import CombUnipotent.CountingProof.Pieri

/-!
# The four ordinary filling routines as paths of Young diagrams

After the two column deletions the routine makes one independent
row deletion, then tests whether the two diagrams interlace. We
record the three residual shapes on the active sides, using the
original left and right labels throughout the recursive swaps.
-/

namespace BMSZ.Counting.LegacyFill
open Pieri

variable {γ : RootType} {P Q : YoungDiagram}

def dSource (γ : RootType) (P Q : YoungDiagram) : YoungDiagram :=
  match γ with
  | .Bplus | .Bminus | .M => Q
  | .C | .D => P

def cSource (γ : RootType) (P U : YoungDiagram) : YoungDiagram :=
  match γ with
  | .Bplus | .Bminus | .M => P
  | .C | .D => U

/-- The third operation deletes s on the right for C. For all other
labels it deletes r on the side indicated in the step table. -/
def rowSource (γ : RootType) (Q U V : YoungDiagram) : YoungDiagram :=
  match γ with
  | .Bplus | .Bminus | .M => U
  | .C => Q
  | .D => V

/-- The final operation appends one letter to an initial column of
dots. The shape opposite this operation is the common dot shape. -/
def lastSource (γ : RootType) (V W : YoungDiagram) : YoungDiagram :=
  match γ with
  | .Bplus | .Bminus | .D => W
  | .C | .M => V

def dots (γ : RootType) (Q V W : YoungDiagram) : YoungDiagram :=
  match γ with
  | .Bplus | .Bminus => V
  | .D => Q
  | .C | .M => W

@[ext] structure Steps where
  d : YoungDiagram
  c : YoungDiagram
  row : YoungDiagram

structure Admitted (γ : RootType) (P Q : YoungDiagram) (t : Steps) : Prop where
  d : Horizontal t.d (dSource γ P Q)
  c : Horizontal t.c (cSource γ P t.d)
  row : Vertical t.row (rowSource γ Q t.d t.c)
  last : Vertical (dots γ Q t.c t.row) (lastSource γ t.c t.row)

abbrev Run (γ : RootType) (P Q : YoungDiagram) := {t : Steps // Admitted γ P Q t}

theorem fixedH (P : YoungDiagram) : Horizontal P P :=
  fun _ ↦ ⟨le_rfl,Nat.le_succ _⟩

theorem fixedV (P : YoungDiagram) : Vertical P P :=
  fun _ ↦ ⟨le_rfl,Nat.le_succ _⟩

/-- Restore the original left and right diagrams at all four levels. -/
def pathsOf (a : Run γ P Q) : Ordinary γ P Q := by
  obtain ⟨⟨U,V,W⟩,d,c,r,t⟩ := a
  cases γ with
  | Bplus | Bminus =>
    refine ⟨⟨V,V,V,P,fixedV _,fixedV _,c,fixedH _⟩,
      ⟨V,W,U,U,t,r,fixedH _,d⟩,rfl,?_,?_⟩ <;>
      simp [Pieri.Chain.Allows, DRCSymbol.allowed]
  | C =>
    refine ⟨⟨W,W,V,U,fixedV _,t,c,d⟩,
      ⟨W,Q,Q,Q,r,fixedV _,fixedH _,fixedH _⟩,rfl,?_,?_⟩ <;>
      simp [Pieri.Chain.Allows, DRCSymbol.allowed]
  | D =>
    refine ⟨⟨Q,W,V,U,t,r,c,d⟩,
      ⟨Q,Q,Q,Q,fixedV _,fixedV _,fixedH _,fixedH _⟩,rfl,?_,?_⟩ <;>
      simp [Pieri.Chain.Allows, DRCSymbol.allowed]
  | M =>
    refine ⟨⟨W,V,V,P,t,fixedV _,c,fixedH _⟩,
      ⟨W,W,U,U,fixedV _,r,fixedH _,d⟩,rfl,?_,?_⟩ <;>
      simp [Pieri.Chain.Allows, DRCSymbol.allowed]

def readSteps (a : Ordinary γ P Q) : Steps :=
  match γ with
  | .Bplus | .Bminus | .M => ⟨a.right.c,a.left.r,a.right.s⟩
  | .C => ⟨a.left.c,a.left.r,a.right.dot⟩
  | .D => ⟨a.left.c,a.left.r,a.left.s⟩

theorem read_admitted (a : Ordinary γ P Q) : Admitted γ P Q (readSteps a) := by
  rcases a with ⟨⟨z,s,r,c,h₁,h₂,h₃,h₄⟩,⟨w,x,y,d,g₁,g₂,g₃,g₄⟩,hb,hl,hr⟩
  cases γ <;> simp [Pieri.Chain.Allows, DRCSymbol.allowed] at hl hr
  all_goals
    dsimp at hb
    obtain rfl := hb
    repeat' casesm _ ∧ _
    subst_vars
    constructor <;> assumption

theorem paths_read (a : Ordinary γ P Q) :
    pathsOf ⟨readSteps a,read_admitted a⟩ = a := by
  rcases a with ⟨⟨z,s,r,c,h₁,h₂,h₃,h₄⟩,⟨w,x,y,d,g₁,g₂,g₃,g₄⟩,hb,hl,hr⟩
  cases γ <;> simp [Pieri.Chain.Allows, DRCSymbol.allowed] at hl hr
  all_goals
    dsimp at hb
    obtain rfl := hb
    repeat' casesm _ ∧ _
    subst_vars
    rfl

def pathsEquiv (γ : RootType) (P Q : YoungDiagram) : Run γ P Q ≃ Ordinary γ P Q where
  toFun := pathsOf
  invFun a := ⟨readSteps a, read_admitted a⟩
  left_inv a := by
    rcases a with ⟨⟨U,V,W⟩,d,c,r,t⟩
    cases γ <;> rfl
  right_inv := paths_read

def paintings (γ : RootType) (P Q : YoungDiagram) : Run γ P Q ≃ PBPSet γ P Q :=
  (pathsEquiv γ P Q).trans (ordinaryEquiv γ P Q).symm

open LayerCuts

/-- The column as stored by the filling routines, with the empty
string as the value beyond the last column. -/
def column (D : PaintedYoungDiagram) (j : ℕ) : List DRCSymbol :=
  (List.range (D.shape.colLen j)).map fun i ↦ D.paint i j

def word (A : Cuts) (n j : ℕ) : List DRCSymbol :=
  List.replicate (A.z j) .dot ++ List.replicate (A.t j - A.z j) .s ++
  List.replicate (A.r j - A.t j) .r ++ List.replicate (A.c j - A.r j) .c ++
  List.replicate (n - A.c j) .d

private theorem append_letter {D : PaintedYoungDiagram} {j a b : ℕ} {x : DRCSymbol}
    (hab : a ≤ b) (h : ∀ i, a ≤ i → i < b → D.paint i j = x) :
    ((List.range b).map fun i ↦ D.paint i j) =
      ((List.range a).map fun i ↦ D.paint i j) ++ List.replicate (b-a) x := by
  have hu : (List.range b) = List.range a ++
      (List.range (b-a)).map (fun i ↦ a + i) := by
    simpa [Nat.add_sub_of_le hab] using @List.range_add a (b-a)
  rw [hu, List.map_append, List.map_map]
  congr 1
  rw [List.eq_replicate_iff]
  refine ⟨by simp, ?_⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  rw [List.mem_range] at hi
  exact h (a+i) (by omega) (by omega)

theorem column_draw {A : Cuts} (v : A.Valid P.colLen) (j : ℕ) :
    column (A.draw P) j = word A (P.colLen j) j := by
  have hv := v.col j
  unfold column word
  change ((List.range (P.colLen j)).map fun i ↦ (A.draw P).paint i j) = _
  rw [append_letter (a := A.c j) (x := .d) (by omega),
    append_letter (a := A.r j) (x := .c) (by omega),
    append_letter (a := A.t j) (x := .r) (by omega),
    append_letter (a := A.z j) (x := .s) (by omega),
    append_letter (a := 0) (x := .dot) (Nat.zero_le _)]
  · simp
  all_goals
    intro i ha hb
    rw [Cuts.draw_mem (by omega), Cuts.symbol]
    split_ifs <;> first | rfl | omega

theorem left_word (a : Run γ P Q) (j : ℕ) :
    column (paintings γ P Q a).val.P j =
      word (pathsOf a).left.read (P.colLen j) j :=
  column_draw (pathsOf a).left.valid j

theorem right_word (a : Run γ P Q) (j : ℕ) :
    column (paintings γ P Q a).val.Q j =
      word (pathsOf a).right.read (Q.colLen j) j :=
  column_draw (pathsOf a).right.valid j

end BMSZ.Counting.LegacyFill
