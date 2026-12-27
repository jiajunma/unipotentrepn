import CombUnipotent.Fock.CovariantTensor
import CombUnipotent.Fock.CovariantConjugate

/-! # The shared determinant cover in signature and plane coordinates -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

namespace Signature
open Matrix
open scoped ComplexConjugate

/-- Signature coordinates for the common plane in the two lifts. -/
def plane : V middle ≃ₗ[ℂ] Plane where
  toFun v := (v (.inl (0 : Fin 1)),v (.inr (0 : Fin 1)))
  invFun p := Sum.elim (fun _ ↦ p.1) (fun _ ↦ p.2)
  left_inv v := by
    funext i
    rcases i with i|i <;> fin_cases i <;> rfl
  right_inv p := rfl
  map_add' v w := rfl
  map_smul' c v := rfl

theorem plane_apply (v : V middle) :
    plane v = (v (.inl (0 : Fin 1)),v (.inr (0 : Fin 1))) := rfl

theorem sum_middle (f : Axis middle → ℂ) :
    ∑ i, f i = f (.inl (0 : Fin 1)) + f (.inr (0 : Fin 1)) := by
  delta middle at *
  simp [Axis,Fintype.sum_sum_type]

theorem form_plane (v w : V middle) : form (plane v) (plane w) = Q middle v w := by
  rw [Q,sum_middle]
  rw [show sign (Sum.inl (0 : Fin 1) : Axis middle) = 1 from rfl,
    show sign (Sum.inr (0 : Fin 1) : Axis middle) = -1 from rfl]
  simp [form,pair,bar,plane_apply,sub_eq_add_neg]

def coordinates : Sq middle ≃ₐ[ℂ] Mat := Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv

theorem entries (A : Sq middle) : coordinates A =
    !![A (.inl (0 : Fin 1)) (.inl (0 : Fin 1)),A (.inl (0 : Fin 1)) (.inr (0 : Fin 1));A (.inr (0 : Fin 1)) (.inl (0 : Fin 1)),A (.inr (0 : Fin 1)) (.inr (0 : Fin 1))] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem coordinates_det (A : Sq middle) : (coordinates A).det = A.det :=
  Matrix.det_reindex_self finSumFinEquiv A

theorem plane_action (A : Sq middle) (v : V middle) :
    plane (A *ᵥ v) = act (coordinates A) (plane v) := by
  rw [entries]
  simp only [plane_apply,act,mulVec,dotProduct,sum_middle]
  rfl

theorem plane_preserves (A : Sq middle) : Preserves (coordinates A) ↔ Unitary middle A := by
  constructor
  · intro h v w
    rw [← form_plane,← form_plane,plane_action,plane_action,h]
  · intro h v w
    obtain ⟨x,rfl⟩ := plane.surjective v
    obtain ⟨y,rfl⟩ := plane.surjective w
    rw [← plane_action,← plane_action,form_plane,form_plane,h]

def forward (x : group middle) : cover :=
  sheet (coordinates (projection middle x)) (scalar middle x)
    ((plane_preserves _).mpr (form_preserved x)) (scalar_ne_zero x)
    ((show scalar middle x ^ 2 = (projection middle x).det from phase_eq x).trans
      (coordinates_det _).symm)

theorem matrix_forward (x : group middle) :
    matrix (forward x) = coordinates (projection middle x) := rfl

theorem phase_forward (x : group middle) : phase (forward x) = scalar middle x := rfl

def backward (x : cover) : group middle :=
  ⟨(Units.map coordinates.symm.toAlgHom.toMonoidHom x.val.1,x.val.2),by
    constructor
    · change Unitary middle (coordinates.symm (matrix x))
      rw [← plane_preserves,AlgEquiv.apply_symm_apply]
      exact matrix_preserves x
    · change phase x ^ 2 = (coordinates.symm (matrix x)).det
      rw [← coordinates_det,AlgEquiv.apply_symm_apply,phase_squared]⟩

def identify : group middle ≃* cover where
  toFun := forward
  invFun := backward
  left_inv x := group_ext (coordinates.symm_apply_apply _) rfl
  right_inv x := cover_ext (coordinates.apply_symm_apply _) rfl
  map_mul' x y := by
    apply cover_ext
    · rw [matrix_forward,map_mul,map_mul,map_mul,matrix_forward,matrix_forward]
    · rw [phase_forward,map_mul,map_mul,phase_forward,phase_forward]

theorem identify_opposite (x : group middle) :
    identify (involution middle x) = opposition (identify x) := by
  apply cover_ext
  · change coordinates ((projection middle x).map (starRingEnd ℂ)) =
      conjugate (coordinates (projection middle x))
    rw [entries,entries]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rfl

end Signature

end BMSZ.UnitaryFock.Covariant
