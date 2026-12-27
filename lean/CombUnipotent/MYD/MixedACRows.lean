import CombUnipotent.MYD.ACInjectionRows
import CombUnipotent.MYD.MarkedProductFibre
import CombUnipotent.Orbit.InductionCycle

/-!
# Mixed dual partitions with a rectangular BV orbit

For each ordinary type, one bad pair of height n adds exactly two columns to a
rectangle. The weak induction formula in Construction (9.38) then has one term
of multiplicity one. No rule for transporting marks is used.
-/

namespace BMSZ.Construction.MixedAC
open DualPart Orbit Counting Orbit.SYD MarkedCount
open Analysis (Kind)

/-- The four ordinary families in the convention of Construction. -/
inductive Family
  | B | C | D | M

namespace Family

def kind : Family → Kind
  | B => .B
  | C => .C
  | D => .D
  | M => .M

def residual (f : Family) (n : ℕ) : DualPart :=
  match f with
  | B => [n-1]
  | C => [n+1,n-1,1]
  | D => [n-1,1]
  | M => [n+1,n-1]

def dual (f : Family) (n : ℕ) : DualPart :=
  match f with
  | B => [n,n,n-1]
  | C => [n+1,n,n,n-1,1]
  | D => [n,n,n-1,1]
  | M => [n+1,n,n,n-1]

def source (f : Family) (n : ℕ) : SYD :=
  match f with
  | B | D => [(n,0)]
  | C | M => [(0,0),(n,0)]

def target (f : Family) (n : ℕ) : SYD := (0,0) :: (0,0) :: f.source n

def Valid (f : Family) (n : ℕ) : Prop :=
  4 ≤ n ∧ n % 2 = badParity (root f.kind)

variable {f : Family} {n : ℕ}

theorem orbit (h : f.Valid n) : DualOrbit (f.dual n) (root f.kind) := by
  obtain ⟨hn,hp⟩ := h
  cases f <;> simp [kind,root,badParity,oddRows] at hp <;>
    refine ⟨List.Pairwise.sortedGE ?_,?_,?_,?_⟩
  all_goals simp [dual,kind,root,badParity,oddRows,List.count_cons]
  all_goals first | omega | (intro k hk; split_ifs <;> omega)

theorem parts (h : f.Valid n) :
    good (f.dual n) f.kind = f.residual n ∧ bad (f.dual n) f.kind = [n] := by
  obtain ⟨hn,hp⟩ := h
  cases f <;> simp [kind,root,badParity,oddRows] at hp
  all_goals
    have hp' : (n-1)%2 = 1 - n%2 := by omega
    have hp'' : (n+1)%2 = 1 - n%2 := by omega
    simp [dual,kind,root,residual,good,bad,goodRows,glColumns,parityRows,halfOther,oddRows,
      hp',hp'',hp,halfPairs]

theorem good_input (h : f.Valid n) : OrbitInput (f.residual n) (root f.kind) := by
  rw [← (parts h).1]
  exact (orbit h).good

theorem no_four (h : f.Valid n) : NoFour (f.dual n) := by
  have hr := regular_eq (orbit h).sorted (orbit h).positive
  intro i hi
  rw [row,row,hr]
  have hn := h.1
  by_cases hu : i ≤ 5
  · interval_cases i <;> cases f <;> simp [dual] <;> omega
  · have hl : (f.dual n).length ≤ i-1 := by cases f <;> simp [dual] <;> omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hl]

theorem quasi (h : f.Valid n) : Quasi (f.residual n) (root f.kind) := by
  intro j
  rw [row,row,(good_input h).regular]
  have hn := h.1
  by_cases hu : j ≤ 1
  · interval_cases j <;> cases f <;> simp [residual,kind,root,RootType.pairStart] <;> omega
  · have hl : (f.residual n).length ≤ (root f.kind).pairStart j - 1 := by
      cases f <;> simp [residual,kind,root,RootType.pairStart] <;> omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hl]

theorem source_bv (h : f.Valid n) :
    bvCols (f.residual n) (root f.kind) = cols (f.source n) := by
  have hn := h.1
  have hx : n+1 ≠ n-1 := by omega
  cases f <;> simp [residual,kind,root,bvCols,bvPairs,source,cols,rows,hx] <;> omega

theorem full_bv (h : f.Valid n) : HasShape (f.target n) (bvFull (f.dual n) (root f.kind)) := by
  intro i
  rw [(orbit h).bv_columns]
  change _ = (glRaw (bvCols (good _ _) _) (bad _ _)).getD i 0
  rw [(parts h).1,(parts h).2,source_bv h]
  have hg : glRaw (cols (f.source n)) [n] = cols (f.target n) := by
    apply List.Perm.eq_of_pairwise' (glRaw_sorted _ _).pairwise (sorted _).pairwise
    apply (glRaw_perm _ _).trans
    cases f <;> simp [source,target,cols,rows]
  rw [hg]

theorem real_form (h : f.Valid n) :
    Form (f.dual n) f.kind (sig (f.target n)) ∧
      Fits (f.dual n) f.kind (sig (f.target n)) ∧
      reduced (f.dual n) f.kind (sig (f.target n)) = sig (f.source n) := by
  have hb : nb (f.dual n) f.kind = n := by rw [nb,(parts h).2]; simp
  have hn := h.1
  cases f <;> simp only [Fits,reduced,hb,TypeA.residual] <;>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    simp [dual,kind,root,orbitDim,RowOK,oddFree,quaternionic,source,target,sig,fc] <;> omega

end Family
end BMSZ.Construction.MixedAC
