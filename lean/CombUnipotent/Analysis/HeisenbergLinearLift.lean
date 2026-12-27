import CombUnipotent.Analysis.HeisenbergCotangentVacuum

/-! # The genuine lift of a subgroup preserving the two polarizations -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory

variable {l : ℕ}

theorem dot_ext {x y : Coord l} (h : ∀ z, dot x z = dot y z) : x = y := by
  funext i
  simpa [dot] using h (fun j ↦ if j = i then 1 else 0)

variable (G : Type*) [Group G] [TopologicalSpace G]

structure Polarized (l : ℕ) where
  motion : G → Cotangent l
  one : ∀ x, (motion 1).base x = x
  mul : ∀ g h x, (motion (g*h)).base x = (motion g).base ((motion h).base x)
  cont : ∀ x, Continuous fun g ↦ (motion g).base x

namespace Polarized
variable {G} (A : Polarized G l)

theorem fiber_mul (g h : G) (x : Coord l) :
    (A.motion (g*h)).fiber x = (A.motion g).fiber ((A.motion h).fiber x) := by
  apply dot_ext
  intro z
  obtain ⟨y,rfl⟩ := (A.motion (g*h)).base.surjective z
  rw [Cotangent.adj,A.mul,Cotangent.adj,Cotangent.adj]

theorem inverse (g : G) : (A.motion g).base.symm = (A.motion g⁻¹).base := by
  apply ContinuousLinearEquiv.ext
  funext x
  apply (A.motion g).base.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,← A.mul,mul_inv_cancel,A.one]

variable [IsTopologicalGroup G]

def oscillator : Oscillator G l where
  atPoint g := (A.motion g).lift
  one u := by
    ext x
    simp only [Cotangent.lift_op,Cotangent.op_apply,A.inverse,inv_one,A.one]
  mul g h u := by
    ext x
    simp only [Cotangent.lift_op,Cotangent.op_apply,A.inverse,mul_inv_rev,A.mul]
  strong := Cotangent.strong A.motion A.cont (by
    intro x
    simp only [A.inverse]
    exact (A.cont x).comp continuous_inv)

theorem sym_mul (g h : G) (x : Point l) :
    (A.oscillator.atPoint (g*h)).sym x =
      (A.oscillator.atPoint g).sym ((A.oscillator.atPoint h).sym x) := by
  simp only [oscillator,Cotangent.lift_sym,A.mul,A.fiber_mul]

theorem vacuum_positive (g : G) :
    ∃ b : ℝ, 0 < b ∧ pairing ((A.oscillator.atPoint g).op (Vacuum.vector l)) (Vacuum.vector l) = b :=
  (A.motion g).positive

theorem orthogonal (g : G)
    (h : ∀ x y, dot ((A.motion g).base x) ((A.motion g).base y) = dot x y) :
    (A.oscillator.atPoint g).UnitaryFrame ∧
    (A.oscillator.atPoint g).op (Vacuum.vector l) = Vacuum.vector l := by
  have he : (A.motion g).fiber = (A.motion g).base := by
    apply ContinuousLinearEquiv.ext
    funext x
    apply dot_ext
    intro z
    obtain ⟨y,rfl⟩ := (A.motion g).base.surjective z
    rw [Cotangent.adj,h]
  exact ⟨(A.motion g).lift_unitary he,(A.motion g).lift_fixed he⟩

end Polarized

end BMSZ.Analysis.Heisenberg
