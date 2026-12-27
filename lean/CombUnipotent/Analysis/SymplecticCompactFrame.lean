import CombUnipotent.Analysis.SymplecticCover
import CombUnipotent.Analysis.HeisenbergOrthogonal

/-! # The compact unitary group of the real phase space in arbitrary rank -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.CompactFrame
open Module Real Heisenberg
open scoped InnerProductSpace

variable {l : ℕ}

abbrev Endo (l : ℕ) := Phase l →L[ℝ] Phase l

def good (A : Endo l) : Prop := ∀ x, ‖A x‖ = ‖x‖ ∧ A (turn l x) = turn l (A x)

def subgroup (l : ℕ) : Subgroup (Endo l)ˣ where
  carrier := {u | good u.val}
  one_mem' := fun x ↦ ⟨rfl,rfl⟩
  mul_mem' {u v} hu hv x := by
    change good u.val at hu
    change good v.val at hv
    exact ⟨(hu (v.val x)).1.trans (hv x).1,(congrArg u.val (hv x).2).trans (hu (v.val x)).2⟩
  inv_mem' {u} hu x := by
    let A := ContinuousLinearEquiv.ofUnit u
    change ∀ y, ‖A y‖ = ‖y‖ ∧ A (turn l y) = turn l (A y) at hu
    change ‖A.symm x‖ = ‖x‖ ∧ A.symm (turn l x) = turn l (A.symm x)
    obtain ⟨y,rfl⟩ := A.surjective x
    rw [← (hu y).2,A.symm_apply_apply,A.symm_apply_apply]
    exact ⟨(hu y).1.symm,rfl⟩

abbrev K (l : ℕ) := ↥(subgroup l)

theorem good_closed (l : ℕ) : IsClosed {A : Endo l | good A} := by
  simp only [good,Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  have h (y : Phase l) : Continuous (fun A : Endo l ↦ A y) :=
    continuous_id'.clm_apply continuous_const
  exact (isClosed_eq (h x).norm continuous_const).inter
    (isClosed_eq (h (turn l x)) ((turn l).continuous_of_finiteDimensional.comp (h x)))

theorem good_bijective (A : Endo l) (h : good A) : Function.Bijective A := by
  have hi : Function.Injective A := by
    intro x y e
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (by rw [← (h (x-y)).1,map_sub,e,sub_self,norm_zero]))
  exact ⟨hi,LinearMap.injective_iff_surjective (f := A.toLinearMap) |>.mp hi⟩

theorem good_compact (l : ℕ) : IsCompact {A : Endo l | good A} := by
  apply (isCompact_closedBall (0 : Endo l) 1).of_isClosed_subset (good_closed l)
  intro A h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact A.opNorm_le_bound zero_le_one fun x ↦ ((h x).1.trans (one_mul _).symm).le

instance compact (l : ℕ) : CompactSpace (K l) := by
  apply isCompact_iff_compactSpace.mp
  rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
  have he : Units.val '' ((subgroup l : Set (Endo l)ˣ)) = {A : Endo l | good A} := by
    ext A
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro h
      let z := ContinuousLinearMap.isUnit_iff_bijective.mpr (good_bijective A h)
      exact ⟨z.unit,h,z.unit_spec⟩
  rw [he]
  exact good_compact l

def U (k : K l) : Phase l ≃ₗᵢ[ℝ] Phase l where
  toLinearEquiv := (ContinuousLinearEquiv.ofUnit k.val).toLinearEquiv
  norm_map' x := (k.property x).1

theorem comm (k : K l) (x) : U k (turn l x) = turn l (U k x) := (k.property x).2

theorem onto (u : Phase l ≃ₗᵢ[ℝ] Phase l) (h : ∀ x, u (turn l x) = turn l (u x)) :
    ∃ k, U k = u := by
  let a := (ContinuousLinearEquiv.unitsEquiv ℝ (Phase l)).symm u.toContinuousLinearEquiv
  exact ⟨⟨a,fun x ↦ ⟨u.norm_map x,h x⟩⟩,by ext1 x; rfl⟩

theorem cont (x : Phase l) : Continuous fun k : K l ↦ U k x :=
  (Units.continuous_val.comp continuous_subtypeVal).clm_apply continuous_const

end BMSZ.Analysis.Symplectic.CompactFrame
