import CombUnipotent.Howe.WeylSymbol

/-!
# Multiplication of the highest symbols

Induct on the word length of the left factor. All terms from
the previous filtration level disappear. A generator contributes
precisely the linear function obtained from the alternating form.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}
variable [Nontrivial D]

theorem symbol_mul (hu : u ∈ a.piece n) (hv : v ∈ a.piece m) :
    a.symbol (n+m) (u*v) = a.symbol n u * a.symbol m v := by
  induction n generalizing u with
  | zero =>
    obtain ⟨c,rfl⟩ := a.constant hu
    rw [Nat.zero_add,smul_mul_assoc,one_mul,map_smul,map_smul,a.symbol_one,smul_mul_assoc,one_mul]
  | succ n ih =>
    rw [Nat.succ_add]
    apply a.step hu
    · intro z hz
      rw [a.zero_symbol hz,a.zero_symbol (a.product hz hv),zero_mul]
    · intro y z hz
      rw [mul_assoc,a.symbol_step _ (a.product hz hv),ih hz,a.symbol_step _ hz,mul_assoc]
    intro z w h k
    rw [add_mul,map_add,map_add,h,k,add_mul]

theorem symbol_pow (hu : u ∈ a.piece n) (k : ℕ) :
    u^k ∈ a.piece (n*k) ∧ a.symbol (n*k) (u^k) = (a.symbol n u)^k := by
  induction k with
  | zero => simpa [a.symbol_one] using a.unit_mem 0
  | succ k ih =>
    rw [Nat.mul_succ,pow_succ,pow_succ,a.symbol_mul ih.1 hu,ih.2]
    exact ⟨a.product ih.1 hu,rfl⟩

theorem symbol_word (x : E) (n : ℕ) :
    a.gen x ^ n ∈ a.piece n ∧ a.symbol n (a.gen x ^ n) = (fun y ↦ B y x)^n := by
  simpa only [one_mul,a.linear_symbol] using a.symbol_pow (a.letter x) n

theorem symbol_exchange [FiniteDimensional ℂ E] (hB : B.Nondegenerate)
    (hu : u ∈ a.piece n) (hv : v ∈ a.piece (m+1)) :
    u*v - v*u ∈ a.piece (n+m) := by
  have h := a.product hu hv
  have k := a.product hv hu
  rw [Nat.add_comm (m+1)] at k
  apply (a.symbol_iff hB (Submodule.sub_mem _ h k)).mp
  change a.symbol (n+(m+1)) (u*v - v*u) = 0
  rw [map_sub,a.symbol_mul hu hv,Nat.add_comm n (m+1),a.symbol_mul hv hu,mul_comm,sub_self]

end CCR
end BMSZ.Howe
