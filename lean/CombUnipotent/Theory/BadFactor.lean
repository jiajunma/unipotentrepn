import CombUnipotent.Theory.SplitCartan

/-! # The isolated bad factor of (6.19) and its entire parity decomposition -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

namespace BadFactor
variable {s : Kind} {xs : DualPart} {h : DualOrbit xs (root s)}

def kind : Kind → Kind
  | .C => .D
  | .Cstar => .Dstar
  | s => s

def rows (xs : DualPart) (s : Kind) := glRaw [] (bad xs s)

def base (s : Kind) : Signs := if s = .B then (0,1) else (0,0)
def sign (xs : DualPart) (s : Kind) : Signs := (nb xs s,nb xs s + (base s).2)

theorem kind_root (s : Kind) : root (kind s) ≠ .C ∧
    badParity (root (kind s)) = badParity (root s) ∧
    quaternionic (kind s) = quaternionic s ∧
    Roots.ambient (.classical (kind s)) = Roots.badType (.classical s) := by
  cases s <;> exact ⟨by decide,rfl,rfl,rfl⟩

theorem dual (h : DualOrbit xs (root s)) : DualOrbit (rows xs s) (root (kind s)) := by
  have hp := glRaw_perm [] (bad xs s)
  refine ⟨glRaw_sorted _ _,?_,?_,?_⟩
  · intro k hk
    have hm : k ∈ bad xs s := by simpa using hp.subset hk
    exact (h.gl k hm).1
  · rw [rows,glRaw_sum,ite_eq_right (kind_root s).1,List.sum_nil]
    omega
  · intro k _
    rw [rows,hp.count_eq,List.count_append,List.count_append,List.count_nil]
    omega

theorem zero (s : Kind) : OrbitInput [] (root (kind s)) :=
  ⟨List.Pairwise.nil.sortedGE,by simp,by simp [GoodParity],fun he ↦ ((kind_root s).1 he).elim,
    fun _ ↦ rfl⟩

theorem split (h : DualOrbit xs (root s)) :
    good (rows xs s) (kind s) = [] ∧ bad (rows xs s) (kind s) = bad xs s :=
  (dual h).unique (zero s) h.gl_sorted
    (fun k hk ↦ (h.gl k hk).2.trans (kind_root s).2.1.symm) rfl

theorem residual (h : DualOrbit xs (root s)) :
    reduced (rows xs s) (kind s) (sign xs s) = base s := by
  have hn : nb (rows xs s) (kind s) = nb xs s := congrArg List.sum (split h).2
  rw [reduced,hn,sign,TypeA.residual]
  cases s <;> simp [base]

theorem relevant (h : DualOrbit xs (root s)) :
    Relevant (rows xs s) (kind s) (sign xs s) .I := by
  refine ⟨?_,fun _ ↦ rfl⟩
  rw [Fits,nb,(split h).2]
  exact ⟨le_rfl,Nat.le_add_right _ _⟩

theorem form (xs : DualPart) (s : Kind) : Form (rows xs s) (kind s) (sign xs s) := by
  constructor
  · cases s <;> simp [root,kind,orbitDim,sign,base,nb,rows,glRaw_sum] <;> omega
  · cases s <;> simp [kind,sign,base,RowOK,oddFree,quaternionic]

end BadFactor

end BMSZ.Theory
