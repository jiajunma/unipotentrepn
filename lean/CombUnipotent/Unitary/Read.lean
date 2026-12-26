import CombUnipotent.Unitary.Kernel
import CombUnipotent.Orbit.RealClasses

/-! # Read all signed rows from a Hermitian nilpotent and identify every power signature -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD

open Module LinearMap
open scoped ComplexConjugate
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace Adjoint
variable [FiniteDimensional ℂ V] (h : Adjoint Q T)

/- The induction on the nilpotency bound follows Orbit/PrimitiveRows. -/
def readFrom (h : Adjoint Q T) : ℕ → ℕ → SYD
  | _,0 => []
  | n,l+1 => h.pair n :: h.readFrom (n+1) l

def read (h : Adjoint Q T) (l : ℕ) : SYD := h.readFrom 0 l

theorem vanishing {i : ℕ} (he : T^i = 0) : h.total i = (0,0) ∧ h.pair i = (0,0) := by
  have hd := h.total_size i
  have ha := h.pair_size i
  rw [powerRank,he,range_zero,finrank_bot] at hd
  unfold column at ha
  rw [he,range_zero,inf_bot_eq,finrank_bot] at ha
  exact ⟨Prod.ext (by dsimp; omega) (by dsimp; omega),
    Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

theorem readFrom_value {n l : ℕ} (he : T^(n+l) = 0) (j : ℕ) :
    value (h.readFrom n l) j = h.pair (n+j) := by
  induction l generalizing n j with
  | zero =>
    rw [readFrom,(h.vanishing (pow_eq_zero_of_le (by omega : n+0 ≤ n+j) he)).2]
    simp [value,List.getD]
  | succ l ih =>
    cases j with
    | zero => simp [readFrom]
    | succ j =>
      rw [readFrom,value_succ,List.tail_cons,ih (by rwa [show n+1+l = n+(l+1) by omega]),
        show n+1+j = n+j.succ by omega]

theorem read_value {l : ℕ} (he : T^l = 0) (j : ℕ) :
    value (h.read l) j = h.pair j := by
  simpa [read] using h.readFrom_value (n := 0) (l := l) (by simpa using he) j

theorem read_rows {n l : ℕ} (he : T^(n+l) = 0) :
    rows (h.readFrom n l) = column T n := by
  induction l generalizing n with
  | zero => rw [readFrom,rows,column,show T^n = 0 from he,range_zero,inf_bot_eq,finrank_bot]
  | succ l ih =>
    rw [readFrom,rows,ih (by rwa [show n+1+l = n+(l+1) by omega])]
    exact h.pair_size _

theorem readFrom_sig {n l : ℕ} (he : T^(n+l) = 0) :
    sig (h.readFrom n l) = h.total n := by
  match l with
  | 0 => rw [readFrom,(h.vanishing (show T^n = 0 from he)).1]; rfl
  | 1 =>
    have ht := h.total_step n
    have hz := (h.vanishing (pow_eq_zero_of_le (by omega : n+1 ≤ n+2) he)).1
    rw [hz,column,he,range_zero,inf_bot_eq,finrank_bot] at ht
    rw [ht]
    simp [readFrom,sig,fc,eqPair,Prod.ext_iff]
  | l+2 =>
    have he' : T^(n+1+1+l) = 0 := by rwa [show n+1+1+l = n+(l+2) by omega]
    have ht := h.read_rows he'
    have hi := readFrom_sig (n := n+1+1) (l := l) he'
    have hp := h.pair_size (n+1)
    rw [readFrom,readFrom,sig_pair,ht,hi,h.total_step n]
    change (h.pair (n+1)).1 + (h.pair (n+1)).2 + column T (n+2) = column T (n+1) at hp
    simp only [show n+1+1 = n+2 by rfl,eqPair,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    omega

theorem readFrom_power {n l : ℕ} (he : T^(n+l) = 0) (j : ℕ) :
    powers (h.readFrom n l) j = h.total (n+j) := by
  induction j generalizing n l with
  | zero => exact h.readFrom_sig he
  | succ j ih =>
    cases l with
    | zero =>
      rw [(h.vanishing (pow_eq_zero_of_le (by omega : n+0 ≤ n+(j+1)) he)).1]
      simp [powers,readFrom,sig]
    | succ l =>
      rw [readFrom,powers_succ,List.tail_cons,show n+(j+1) = n+1+j by omega]
      exact ih (by rwa [show n+1+l = n+(l+1) by omega])

theorem read_power {l : ℕ} (he : T^l = 0) (j : ℕ) :
    powers (h.read l) j = h.total j := by
  simpa [read] using h.readFrom_power (n := 0) (l := l) (by simpa using he) j

theorem read_columns {l : ℕ} (he : T^l = 0) : HasColumns T (cols (h.read l)) := by
  intro i
  have ht := powers_total (h.read l) i
  rw [h.read_power he,h.total_size] at ht
  exact ht

omit [FiniteDimensional ℂ V] in
theorem read_length (n l : ℕ) : (h.readFrom n l).length = l := by
  induction l generalizing n <;> simp_all [readFrom]

theorem shape {xs : DualPart} (hc : HasColumns T xs) : cols (h.read xs.length) = xs := by
  apply List.ext_getElem (by rw [len_cols,read,h.read_length])
  intro i hi hi'
  have he := ((h.read_columns hc.kill).height i).trans (hc.height i).symm
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi',Option.getD_some] using he

end Adjoint

end BMSZ.TypeA.Induction
