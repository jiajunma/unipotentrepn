import CombUnipotent.Fock.OppositionDual
import CombUnipotent.Unitary.LiftInputs

/-! # Signed column data for the theta-stable parabolics of U(p,q) -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

/-- The ordered column signatures, read from the first column.
The signed input records multiplicities by row length. -/
def columns : SYD → List Signs
  | [] => []
  | a :: E => SYD.fc (a :: E) :: columns E

def dimension (s : Signs) : ℕ := s.1 + s.2

theorem column_sizes (E : SYD) : (columns E).map dimension = E.cols := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    rw [columns,List.map_cons,ih,SYD.cols]
    exact congrArg (· :: SYD.cols E) (SYD.fc_total _)

theorem column_sum (E : SYD) : (columns E).sum = E.sig := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    rw [columns,List.sum_cons,ih]
    simp only [SYD.sig,SYD.fc,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    omega

/-- Ordered signature data for an arbitrary theta-stable parabolic. -/
structure Blocks (pq : Signs) where
  signs : List Signs
  total : signs.sum = pq
  positive : ∀ s ∈ signs, 0 < dimension s

namespace Blocks
variable {pq : Signs} (B : Blocks pq)

abbrev Index := Fin B.signs.length

def part (i : B.Index) : Signs := B.signs.get i

def d (i : B.Index) : ℕ := dimension (B.part i)

def lengths : DualPart := B.signs.map dimension

theorem lengths_eq : B.lengths = List.ofFn B.d := by
  apply List.ext_getElem
  · simp [lengths]
  intro i hi hi'
  simp [lengths,d,part]

theorem mem_lengths (i : B.Index) : B.d i ∈ B.lengths := by
  rw [B.lengths_eq,List.mem_ofFn]
  exact ⟨i,rfl⟩

theorem d_pos (i : B.Index) : 0 < B.d i :=
  B.positive _ (List.get_mem _ i)

theorem sum_lengths : B.lengths.sum = pq.1 + pq.2 := by
  have h (ys : List Signs) : (ys.map dimension).sum = dimension ys.sum := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      simp only [List.map_cons,List.sum_cons,ih,dimension,Prod.fst_add,Prod.snd_add]
      omega
  exact (h B.signs).trans (congrArg dimension B.total)

theorem sum_d : ∑ i, B.d i = pq.1 + pq.2 := by
  rw [← Fin.sum_ofFn,← B.lengths_eq,B.sum_lengths]

def ofSigned {E : SYD} (hs : E.sig = pq) (hp : ∀ n ∈ E.cols, 0 < n) : Blocks pq where
  signs := columns E
  total := (column_sum E).trans hs
  positive s h := hp _ (by rw [← column_sizes]; exact List.mem_map_of_mem h)

theorem lengths_ofSigned {E : SYD} (hs : E.sig = pq) (hp : ∀ n ∈ E.cols, 0 < n) :
    (ofSigned hs hp).lengths = E.cols := column_sizes E

end Blocks

theorem lengths_positive (μ : YoungDiagram) : ∀ n ∈ μ.colLens, 0 < n := by
  intro n hn
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hn
  rw [YoungDiagram.getElem_colLens]
  rw [YoungDiagram.length_colLens] at hi
  exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hi)

def ofPUP (t : PUP) : Blocks t.group.2 :=
  Blocks.ofSigned (E := t.signData) t.signature_eq (by rw [t.shape_eq]; exact lengths_positive _)

theorem pup_lengths (t : PUP) : (ofPUP t).lengths = t.shape.colLens :=
  (column_sizes t.signData).trans t.shape_eq

theorem pup_good (t : PUP) : TypeA.Good t.cover (ofPUP t).lengths := by
  rw [pup_lengths]
  exact t.good

end BMSZ.Theory.GoodUnitary.Fair
