import CombUnipotent.Analysis.SymplecticNormalization
import CombUnipotent.Analysis.CartanLieFormula

/-! # The compact square root cover and the line of (4.6) and (4.7) -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}


namespace CompactLine

theorem positive_mul (g h : C.realGroup) (hh : h.val ∈ C.compactGroup) :
    positive C (g*h) = positive C g * positive C h := by
  ext x
  have he : C.S (h.val (plus C x)) = h.val (plus C x) := by rw [S_comm C h hh,S_plus]
  rw [mul_apply_eq_comp,pos_apply,pos_apply,pos_apply,map_add (plus C),map_add (minus C),plus_fixed C he,
    plus_kills C (S_minus _ _),minus_kills C he,minus_fixed C (S_minus _ _),add_zero,zero_add]
  rfl

theorem positive_one (C : ClassicalSpace V) : positive C 1 = 1 :=
  LinearMap.ext (plus_add_minus C)

theorem det_inv (g : C.realGroup) (hg : g.val ∈ C.compactGroup) :
    LinearMap.det (positive C g⁻¹) = (LinearMap.det (positive C g))⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← map_mul,← positive_mul g⁻¹ g hg,inv_mul_cancel,positive_one,map_one]

def cover (C : ClassicalSpace V) : Subgroup (C.realGroup × ℂˣ) where
  carrier := {a | a.1.val ∈ C.compactGroup ∧ (a.2.val)^2 = LinearMap.det (positive C a.1)}
  one_mem' := ⟨C.compactGroup.one_mem,by simp [positive_one]⟩
  mul_mem' := by
    rintro ⟨g,u⟩ ⟨h,v⟩ ⟨hg,hu⟩ ⟨hh,hv⟩
    exact ⟨C.compactGroup.mul_mem hg hh,by
      change ((u:ℂ) * (v:ℂ)) ^ 2 = LinearMap.det (positive C (g*h))
      rw [mul_pow,hu,hv,positive_mul g h hh,map_mul]⟩
  inv_mem' := by
    rintro ⟨g,u⟩ ⟨hg,hu⟩
    exact ⟨C.compactGroup.inv_mem hg,by
      change (↑(u⁻¹):ℂ)^2 = LinearMap.det (positive C g⁻¹)
      rw [Units.val_inv_eq_inv_val,inv_pow,hu,det_inv g hg]⟩

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}


/-- The compact metaplectic cover in the standard pullback model. -/
structure Metaplectic (A : Defining S t) where
  equiv : Kernel.compact A.data.rep ≃* cover A.space
  over : ∀ k, (equiv k).val.1 = A.data.rep k

theorem matched_phase (h : Polar.Lie.Matched A.space S) (hu : unitaryGrade S.kind) :
    A.space.d = -1 := by
  rw [h.d]
  rcases hu with hu|hu|hu <;> simp [Polar.Lie.grading,hu]

end CompactLine
end BMSZ.Analysis.Symplectic.Two
