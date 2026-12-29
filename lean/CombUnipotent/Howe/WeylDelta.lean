import CombUnipotent.Howe.WeylWords

/-!
# Commuting commutators and the Weyl filtration

An inner derivation by a linear generator contracts a word with the
underlying bilinear form. All these contractions commute, even before
passing to the associated graded algebra.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

def delta : E →ₗ[ℂ] Module.End ℂ D :=
  ((LinearMap.mul ℂ D) - (LinearMap.mul ℂ D).flip).comp a.gen

theorem delta_apply (x : E) (u : D) : a.delta x u = a.gen x * u - u * a.gen x := rfl

theorem delta_one (x : E) : a.delta x 1 = 0 := by rw [delta_apply,mul_one,one_mul,sub_self]

theorem delta_gen (x y : E) : a.delta x (a.gen y) = B x y • (1 : D) := a.relation x y

theorem leibniz (x : E) (u v : D) : a.delta x (u*v) = a.delta x u * v + u * a.delta x v := by
  simp only [delta_apply,sub_mul,mul_sub,mul_assoc]
  abel

theorem delta_left (x y : E) (u : D) :
    a.delta x (a.gen y * u) = B x y • u + a.gen y * a.delta x u := by
  rw [a.leibniz,a.delta_gen,smul_mul_assoc,one_mul]

theorem commute (x y : E) : Commute (a.delta x) (a.delta y) := by
  change a.delta x * a.delta y = a.delta y * a.delta x
  ext z
  change a.delta x (a.delta y z) = a.delta y (a.delta x z)
  rw [a.delta_apply y z,map_sub,a.delta_left,a.leibniz,a.delta_gen,mul_smul_comm,mul_one,
    a.delta_apply y (a.delta x z)]
  abel

theorem lower (x : E) (h : u ∈ a.piece (n+1)) : a.delta x u ∈ a.piece n := by
  induction n generalizing u with
  | zero =>
    have hz (z : D) (hz : z ∈ a.piece 0) : a.delta x z = 0 := by
      obtain ⟨c,rfl⟩ := a.constant hz
      rw [map_smul,a.delta_one,smul_zero]
    refine a.step (P := fun v ↦ a.delta x v ∈ a.piece 0) h ?_ ?_ ?_
    · intro z h
      rw [hz z h];exact Submodule.zero_mem _
    · intro y z h
      rw [delta_left,hz z h,mul_zero,add_zero]
      exact Submodule.smul_mem _ _ h
    intro y z hy hz'
    rw [map_add];exact Submodule.add_mem _ hy hz'
  | succ n ih =>
    refine a.step (P := fun v ↦ a.delta x v ∈ a.piece (n+1)) h ?_ ?_ ?_
    · intro z h
      exact a.increasing (Nat.le_succ _) (ih h)
    · intro y z h
      rw [delta_left]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h) (a.left y (ih h))
    intro y z hy hz
    rw [map_add];exact Submodule.add_mem _ hy hz

theorem vanish (x : E) (h : u ∈ a.piece n) : (a.delta x ^ (n+1)) u = 0 := by
  induction n generalizing u with
  | zero =>
    obtain ⟨c,rfl⟩ := a.constant h
    rw [pow_one,map_smul,a.delta_one,smul_zero]
  | succ n ih =>
    rw [pow_succ]
    exact ih (a.lower x h)

theorem iterate (x y : E) (u : D) (n : ℕ) :
    (a.delta x ^ (n+1)) (a.gen y * u) =
      ((n+1 : ℕ) : ℂ) • B x y • (a.delta x ^ n) u +
        a.gen y * (a.delta x ^ (n+1)) u := by
  induction n with
  | zero =>
    rw [pow_one,pow_zero,Nat.cast_one,one_smul]
    exact a.delta_left x y u
  | succ n ih =>
    rw [pow_succ' _ (n+1),mul_apply_eq_comp,ih,map_add,map_smul,map_smul,
      a.delta_left,mul_apply_eq_comp,Nat.cast_succ (n+1),add_smul,one_smul,add_assoc]
    rw [pow_succ' _ n,mul_apply_eq_comp]

end CCR
end BMSZ.Howe
