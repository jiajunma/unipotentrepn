import CombUnipotent.Analysis.PrincipalWittInduced
import CombUnipotent.Analysis.HeisenbergFormVolume

/-! # Two quaternionic columns in real Schrödinger coordinates -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three.Split
open Heisenberg Real

abbrev V := Space × Space
abbrev Index := Fin 2 × Fin 3 × Fin 4

def append (n m : ℕ) : (Coord n × Coord m) ≃L[ℝ] Coord (n+m) :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (Fin.appendEquiv n m : (Coord n × Coord m) ≃ Coord (n+m))
    map_add' := by
      intro x y
      change Fin.append (x.1+y.1) (x.2+y.2) = Fin.append x.1 x.2 + Fin.append y.1 y.2
      funext i
      cases i using Fin.addCases <;> simp only [Pi.add_apply,Fin.append_left,Fin.append_right]
    map_smul' := by
      intro r x
      change Fin.append (r • x.1) (r • x.2) = r • Fin.append x.1 x.2
      funext i
      cases i using Fin.addCases <;> simp only [Pi.smul_apply,Fin.append_left,Fin.append_right] }

theorem append_dot {n m : ℕ} (x y : Coord n × Coord m) :
    dot (append n m x) (append n m y) = dot x.1 y.1 + dot x.2 y.2 := by
  change dot (Fin.append x.1 x.2) (Fin.append y.1 y.2) = _
  rw [dot,Fin.sum_univ_add (a := n) (b := m)]
  simp only [Fin.append_left,Fin.append_right,dot]

def col : Space ≃L[ℝ] Coord 12 :=
  (flatten.prodCongr ((flatten.prodCongr flatten).trans (append 4 4))).trans (append 4 8)

def pack : V ≃L[ℝ] Coord 24 := (col.prodCongr col).trans (append 12 12)

theorem flat_norm (x : Quat) : dot (flatten x) (flatten x) = size x := by
  simpa [dot,Polar.sqLen,pow_two] using flatten_sq x

theorem col_norm (x : Space) : dot (col x) (col x) = datum.dot x x := by
  simp only [col,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.prodCongr_apply]
  rw [append_dot (n := 4) (m := 8)]
  dsimp only
  rw [append_dot (n := 4) (m := 4)]
  simp only [flat_norm,dot_self,energy,add_assoc]

theorem col_dot (x y : Space) : dot (col x) (col y) = datum.dot x y := by
  have he := col_norm (x+y)
  rw [map_add,add_dot,dot_add,dot_add,dot_comm (col y) (col x),col_norm,col_norm,
    map_add datum.dot,LinearMap.add_apply,map_add,map_add,datum.symm y x] at he
  linarith

theorem pack_dot (x y : V) : dot (pack x) (pack y) =
    datum.dot x.1 y.1 + datum.dot x.2 y.2 := by
  simp only [pack,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.prodCongr_apply]
  rw [append_dot (n := 12) (m := 12)]
  simp only [col_dot]

def index : Index ≃ Fin 24 :=
  ((Equiv.refl (Fin 2)).prodCongr (finProdFinEquiv (m := 3) (n := 4))).trans finProdFinEquiv

def readCol (x : Space) : Fin 3 → Quat := ![x.1,x.2.1,x.2.2]
def read (x : V) : Fin 2 → Space := ![x.1,x.2]

theorem pack_index (x : V) (i : Fin 2) (j : Fin 3) (k : Fin 4) :
    pack x (index (i,j,k)) = flatten (readCol (read x i) j) k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

end BMSZ.Analysis.Principal.Model.Witt.Three.Split
