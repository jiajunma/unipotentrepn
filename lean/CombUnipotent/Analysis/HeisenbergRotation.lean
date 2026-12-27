import CombUnipotent.Analysis.HeisenbergMixed
import CombUnipotent.Analysis.HeisenbergUnique

/-! # Compact changes of symplectic frame preserve the vacuum line -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory Real
open scoped InnerProductSpace

variable {l : ℕ}

theorem pairing_eq {u v : Model l} (h : ∀ w, pairing u w = pairing v w) : u = v := by
  have hi : Function.Injective (wave (l := l)) :=
    SchwartzMap.injective_toLp (p := 2) (by simp) volume
  have he : ⟪wave (u-v),wave u⟫_ℂ = ⟪wave (u-v),wave v⟫_ℂ :=
    (inner_eq _ _).trans ((h _).trans (inner_eq _ _).symm)
  apply hi
  rw [← sub_eq_zero,← inner_self_eq_zero (𝕜 := ℂ),← map_sub]
  rw [← sub_eq_zero,← inner_sub_right,← map_sub] at he
  exact he

/-- A unitary operator on the Schwartz vectors implementing a
Heisenberg automorphism. -/
structure Implementer (l : ℕ) where
  op : Model l ≃L[ℂ] Model l
  sym : Point l ≃* Point l
  iso : ∀ u v, pairing (op u) (op v) = pairing u v
  cov : ∀ a u, op (rho a u) = rho (sym a) (op u)

namespace Implementer

variable (T : Implementer l)

/-- Rotation of the q and p axes by a complex-linear change of frame. -/
def UnitaryFrame (T : Implementer l) : Prop :=
  ∀ v : Coord l, ∃ q p : Coord l,
    (∀ t, T.sym (rayPoint q p t) = qline v t) ∧
    (∀ t, T.sym (rayPoint (-p) q t) = pline v t)

theorem derived {q p : Coord l} (a : ℝ → Point l) (b : Model l →L[ℂ] Model l)
    (h : ∀ t, T.sym (rayPoint q p t) = a t) (u : Model l)
    (hd : ∀ x t, HasDerivAt (fun s ↦ rho (a s) (T.op u) x) (rho (a t) (b (T.op u)) x) t) :
    b (T.op u) = T.op (generator q p u) := by
  apply pairing_eq
  intro w
  obtain ⟨y,rfl⟩ := T.op.surjective w
  have ht := test_derivative a (T.op u) (b (T.op u)) (T.op y) hd 0
  have hs := test_derivative (rayPoint q p) u (generator q p u) y (rayPoint_deriv q p u) 0
  have h0 : rayPoint q p 0 = 1 := by simp [rayPoint]; rfl
  have ha : a 0 = 1 := by rw [← h,h0,map_one]
  have he (t : ℝ) : pairing (rho (a t) (T.op u)) (T.op y) =
      pairing (rho (rayPoint q p t) u) y := by rw [← h,← T.cov,T.iso]
  simp only [ha,rho_one] at ht
  simp only [he] at ht
  simp only [h0,rho_one] at hs
  rw [T.iso]
  exact ht.unique hs

theorem vacuum (h : T.UnitaryFrame) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ T.op (Vacuum.vector l) = ζ • Vacuum.vector l := by
  have hv : ∀ i, annihilator (axis i) (T.op (Vacuum.vector l)) = 0 := by
    intro i
    obtain ⟨q,p,hq,hp⟩ := h (axis i)
    rw [annihilator,sub_apply,smul_apply,
      T.derived _ _ hq _ (position_deriv _ _),T.derived _ _ hp _ (momentum_deriv _ _),
      ← map_smul,← map_sub,generator_vacuum,map_zero]
  obtain ⟨ζ,hζ⟩ := (kernel_iff _).mp hv
  refine ⟨ζ,?_,hζ⟩
  have he := wave_isometry _ _ (T.iso (Vacuum.vector l) (Vacuum.vector l))
  simpa only [hζ,map_smul,norm_smul,wave_unit,mul_one] using he

end Implementer
end BMSZ.Analysis.Heisenberg
