import CombUnipotent.Fock.OppositionPhase

/-! # Forgetting the determinant phase and identifying the kernel -/

noncomputable section

namespace BMSZ.UnitaryFock.Opposition
open Module LinearMap BMSZ.Theory BMSZ.UnitaryFock.Covariant
open BMSZ.UnitaryFock.Covariant.Signature
open scoped ComplexConjugate

abbrev plain (g : GroupLabel) : GroupLabel := (false,g.2)

variable {g : GroupLabel}

theorem plain_phase (x : group (plain g)) : scalar (plain g) x = 1 := phase_eq x

def forget (g : GroupLabel) : group g →* group (plain g) where
  toFun x := ⟨(x.val.1,1),form_preserved x,rfl⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (one_mul _).symm)

theorem forget_matrix (x : group g) :
    projection (plain g) (forget g x) = projection g x := rfl

theorem forget_kernel (x : group g) : forget g x = 1 ↔ projection g x = 1 := by
  constructor
  · intro hx
    rw [← forget_matrix,hx,map_one]
  · intro hx
    exact group_ext (by rw [forget_matrix,hx,map_one]) (by rw [plain_phase,map_one])

theorem forget_onto (g : GroupLabel) : Function.Surjective (forget g) := by
  intro y
  have hd : (projection (plain g) y).det ≠ 0 :=
    Matrix.GeneralLinearGroup.det_ne_zero y.val.1
  let z := Complex.exp (Complex.log (projection (plain g) y).det / 2)
  have hz : z ^ 2 = (projection (plain g) y).det := by
    unfold z
    rw [pow_two,← Complex.exp_add,add_halves,Complex.exp_log hd]
  have hn : z ≠ 0 := Complex.exp_ne_zero _
  let c : ℂˣ := if g.1 then Units.mk0 z hn else 1
  have hc : Phase g (projection (plain g) y) c := by
    unfold Phase c
    cases h : g.1 <;> simp [hz]
  let x : group g := ⟨(y.val.1,c),form_preserved y,hc⟩
  exact ⟨x,group_ext rfl ((plain_phase _).trans (plain_phase _).symm)⟩

theorem forget_involution (x : group g) :
    forget g (involution g x) = involution (plain g) (forget g x) :=
  group_ext rfl ((plain_phase _).trans (plain_phase _).symm)

theorem phase_kernel {x : group g} (h : forget g x = 1) :
    scalar g x = 1 ∨ scalar g x = -1 := by
  have hp := phase_eq x
  unfold Phase at hp
  split at hp
  · rw [(forget_kernel _).mp h,Matrix.det_one,sq_eq_one_iff] at hp
    exact hp
  · exact Or.inl hp

theorem phase_injective {x y : group g} (h : forget g x = forget g y)
    (hc : scalar g x = scalar g y) : x = y :=
  group_ext (congrArg (projection (plain g)) h) hc

end BMSZ.UnitaryFock.Opposition
