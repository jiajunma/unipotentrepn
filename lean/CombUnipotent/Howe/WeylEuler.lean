import CombUnipotent.Howe.WeylPolarization

/-!
# The Euler operator modulo words of lower degree

Multiplying each contraction on the left by its dual generator counts
the letters of a word. Commuting the extra left generator across one
letter contributes only lower-degree terms.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

variable [FiniteDimensional ℂ E] {ι : Type} [Fintype ι]
  (b : Basis ι ℂ E) (hB : B.Nondegenerate)

def dualLetter (i : ι) : E := (B.toDual hB).symm (b.coord i)

omit [Fintype ι] in
theorem dualLetter_apply (i : ι) (y : E) :
    B (dualLetter b hB i) y = b.repr y i :=
  LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB) (b.coord i) y

def euler (u : D) : D := ∑ i, a.gen (b i) * a.delta (dualLetter b hB i) u

theorem euler_add (u v : D) :
    a.euler b hB (u+v) = a.euler b hB u + a.euler b hB v := by
  simp only [euler,map_add,mul_add,Finset.sum_add_distrib]

theorem euler_constant (h : u ∈ a.piece 0) : a.euler b hB u = 0 := by
  obtain ⟨c,rfl⟩ := a.constant h
  simp [euler,a.delta_one]

theorem euler_mem (h : u ∈ a.piece n) : a.euler b hB u ∈ a.piece n := by
  cases n with
  | zero => rw [a.euler_constant b hB h];exact Submodule.zero_mem _
  | succ n => exact Submodule.sum_mem _ fun i _ ↦ a.left _ (a.lower _ h)

theorem euler_left (y : E) (u : D) :
    a.euler b hB (a.gen y * u) = a.gen y * u + a.gen y * a.euler b hB u +
      ∑ i, B (b i) y • a.delta (dualLetter b hB i) u := by
  have hh : a.gen y * u = ∑ i, b.repr y i • (a.gen (b i) * u) := by
    conv_lhs => rw [← b.sum_repr y,map_sum,Finset.sum_mul]
    simp only [map_smul,smul_mul_assoc]
  conv_rhs => rw [hh]
  rw [euler,euler,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : a.gen (b i) * a.gen y = B (b i) y • (1 : D) + a.gen y * a.gen (b i) :=
    sub_eq_iff_eq_add.mp (a.relation _ _)
  rw [a.delta_left,dualLetter_apply,mul_add,mul_smul_comm,← mul_assoc,he,add_mul,
    smul_mul_assoc,one_mul,mul_assoc]
  abel

theorem defect (h : u ∈ a.piece (n+1)) :
    a.euler b hB u - (↑(n+1) : ℂ) • u ∈ a.piece n := by
  induction n generalizing u with
  | zero =>
    refine a.step (P := fun v ↦ a.euler b hB v - (↑(0+1 : ℕ) : ℂ) • v ∈ a.piece 0)
      h ?_ ?_ ?_
    · intro v hv
      exact Submodule.sub_mem _ (a.euler_mem b hB hv) (Submodule.smul_mem _ _ hv)
    · intro y v hv
      obtain ⟨c,rfl⟩ := a.constant hv
      rw [a.euler_left,a.euler_constant b hB hv]
      simp [a.delta_one]
    intro v w hv hw
    rw [a.euler_add,smul_add,add_sub_add_comm]
    exact Submodule.add_mem _ hv hw
  | succ n ih =>
    refine a.step (P := fun v ↦ a.euler b hB v - (↑(n+1+1) : ℂ) • v ∈ a.piece (n+1))
      h ?_ ?_ ?_
    · intro v hv
      exact Submodule.sub_mem _ (a.euler_mem b hB hv) (Submodule.smul_mem _ _ hv)
    · intro y v hv
      have he := a.left y (ih hv)
      rw [mul_sub,mul_smul_comm] at he
      have hh : (∑ i, B (b i) y • a.delta (dualLetter b hB i) v) ∈ a.piece (n+1) :=
        a.increasing (Nat.le_succ n) (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (a.lower _ hv))
      rw [a.euler_left,Nat.cast_succ (n+1),add_smul,one_smul]
      convert Submodule.add_mem _ he hh using 1
      abel
    intro v w hv hw
    rw [a.euler_add,smul_add,add_sub_add_comm]
    exact Submodule.add_mem _ hv hw

end CCR
end BMSZ.Howe
