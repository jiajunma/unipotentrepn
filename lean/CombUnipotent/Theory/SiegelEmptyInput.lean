import CombUnipotent.Theory.SiegelEmptyOscillator

/-! # Weyl, reflection and deck tests for zero-dimensional quaternionic oscillators -/

noncomputable section

namespace BMSZ.Theory.SiegelEmpty
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.Symplectic.Two.Inactive ClassicalSpace RootDensity
open ClassicalGroup.Family

variable (S T : ClassicalGroup)

def Quaternionic : Prop := S.sig.kind = .Cstar ∨ S.sig.kind = .Dstar

theorem quaternionic_sign (h : Quaternionic S) : S.space.ε * S.space.d = -1 := by
  rw [S.native.matched.eps,S.native.matched.d]
  rcases h with h | h <;> simp [Polar.Lie.sign,Polar.Lie.diagonal,Polar.Lie.grading,h]

theorem no_real_unit (h : Quaternionic S) {u : ℂ} {x : S.V} (hx : RealUnit S.space u x) :
    False := by
  have he := S.space.J_sq x
  rw [hx.real,hx.real,quaternionic_sign S h,neg_one_smul] at he
  have hz : x = 0 := by
    have ht : (2:ℂ) • x = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact he
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  have hu := hx.unit
  simp [hz,ClassicalSpace.h] at hu

theorem reflection (h : Quaternionic S) (f : S.G → Implementer 0) :
    Fock.ReflectionLift S.native.defining f := by
  rintro _ _ _ ⟨x,hx⟩
  exact (no_real_unit S h hx).elim

theorem deck (h : Quaternionic S) (f : S.G → Implementer 0) (m : ℕ) :
    Fock.ZeroLift S.native.defining f m := by
  intro _ hm
  rcases h with h | h <;> simp [h] at hm

variable [Subsingleton (S.native.defining.V →ₗ[ℂ] T.native.defining.V)] (hd : S.space.IsHoweDual T.space)

theorem input (h : Quaternionic S) (h' : Quaternionic T) :
    Fock.OscillatorInput (pair S.native.defining T.native.defining hd) := by
  refine ⟨⟨fun g _ _ ↦ ⟨lift S.native.defining T.native.defining hd g 1⟩,fun k _ _ ↦ ⟨lift S.native.defining T.native.defining hd 1 k⟩⟩,
    reflection S h _,reflection T h' _,deck S h _ _,deck T h' _ _⟩

end BMSZ.Theory.SiegelEmpty
