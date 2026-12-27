import CombUnipotent.Fock.CovariantShear

/-! # From the Jacobi relations to the two compact generators -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

variable {I J : Type} [Fintype I] [Fintype J]

def bracket (X Y : sp I J) : sp I J :=
  ⟨X.val * Y.val - Y.val * X.val,sp_bracket X.property Y.property⟩

def lift : Mat →ₗ[ℂ] sp I J := standard.codRestrict (sp I J) standard_sp

theorem bracket_lift (X Y : Mat) :
    bracket (lift (I := I) (J := J) X) (lift Y) = lift (X * Y - Y * X) :=
  Subtype.ext (standard_bracket X Y).symm

variable [DecidableEq I] [DecidableEq J]

def generator (i : Site I J) (e : Bool) : sp I J := ⟨shear i e,shear_sp i e⟩

theorem lift_diagonal (e : Bool) :
    lift (I := I) (J := J) (diagonal e) =
      (∑ i : I, bracket (generator (.inl i,e) false) (generator (.inl i,e) true)) -
        ∑ j : J, bracket (generator (.inr j,e) false) (generator (.inr j,e) true) := by
  apply Subtype.ext
  simp only [Submodule.coe_sub,Submodule.coe_sum]
  exact diagonal_eq e

/-- External input on the dense polynomial vectors. The Jacobi relation
only refers to the real Heisenberg variables. No infinitesimal formula
for the action of the symplectic group is prescribed. -/
structure Differential (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] where
  ρ : sp I J →ₗ[ℂ] Module.End ℂ (Poly I J)
  lie : ∀ X Y, ρ (bracket X Y) = ρ X * ρ Y - ρ Y * ρ X
  jacobi : ∀ X v, ρ X * symbol (embed v) - symbol (embed v) * ρ X = symbol (X.val (embed v))

namespace Differential
variable (D : Differential I J)

theorem covariance (X : sp I J) (v : Space I J) :
    D.ρ X * symbol v - symbol v * D.ρ X = symbol (X.val v) := by
  obtain ⟨a,b,rfl⟩ := split_real v
  rw [map_add,map_smul,map_add,map_smul,map_add,map_smul,mul_add,add_mul,
    mul_smul_comm,smul_mul_assoc,← D.jacobi,← D.jacobi]
  apply LinearMap.ext
  intro p
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply]
  module

theorem elementary (i j : Site I J) (e : Bool) (z : Plane) (p : Poly I J) :
    D.ρ (generator i e) (symbolAt j z p) - symbolAt j z (D.ρ (generator i e) p) =
      if j = i then symbolAt i (nil e z) p else 0 := by
  have h := D.covariance (generator i e) (Pi.single j z)
  change _ = symbol (shear i e (Pi.single j z)) at h
  rw [symbol_single,shear_single] at h
  by_cases hji : j = i <;> simpa [hji,symbol_single,mul_apply_eq_comp] using DFunLike.congr_fun h p

def rank (i : Site I J) : RankOne i where
  p := D.ρ (generator i false)
  q := D.ρ (generator i true)
  p_create j p := by
    have h := D.elementary i j false (1,0) p
    simpa [symbolAt,nil,sub_eq_iff_eq_add',add_comm] using h
  p_annihilate j p := by
    have h := D.elementary i j false (0,1) p
    simp [symbolAt,nil] at h
    exact neg_add_eq_zero.mp h |>.symm
  q_create j p := by
    have h := D.elementary i j true (1,0) p
    simpa [symbolAt,nil,sub_eq_zero] using h
  q_annihilate j p := by
    have h := D.elementary i j true (0,1) p
    simp [symbolAt,nil,add_comm] at h
    exact sub_eq_iff_eq_add'.mp (by simpa [sub_eq_add_neg,add_comm] using h)

theorem compact_direction (e : Bool) : D.ρ (lift (diagonal e)) = compact D.rank e := by
  rw [lift_diagonal]
  erw [map_sub D.ρ,map_sum,map_sum]
  simp only [D.lie]
  rfl

theorem torus_direction (e : Bool) : D.ρ (lift (diagonal e)) = torus (pick e) :=
  (D.compact_direction e).trans (compact_eq _ _)

end Differential

end BMSZ.UnitaryFock.Covariant
