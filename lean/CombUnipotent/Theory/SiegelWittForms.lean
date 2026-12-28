import CombUnipotent.Theory.SiegelWittBasis

/-! # Extending the two Gram identities to the defining space -/

noncomputable section

namespace BMSZ.Theory.SiegelWitt
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

namespace Basis
variable (E : Basis u Q)

include E in
theorem move (v w) : R.space.B v (R.space.L w) = R.space.B (R.space.L v) w := by
  rw [R.space.L_move,E.hd,one_mul]

theorem bilinear (v w) : R.space.B v w =
    E.frame.top v ⬝ᵥ Q.J *ᵥ E.frame.top w - E.frame.bottom v ⬝ᵥ Q.J *ᵥ E.frame.bottom w := by
  obtain ⟨x,y,rfl⟩ := E.decompose v
  obtain ⟨z,t,rfl⟩ := E.decompose w
  let D := nativeFrame u.frame.native
  have hz (r s) : R.space.B (E.e r).val (E.e s).val = 0 :=
    D.null _ (E.e r).prop _ (E.e s).prop
  rw [E.top,E.top,E.bottom,E.bottom,map_add R.space.B,LinearMap.add_apply,map_add,map_add,
    R.space.B_L,hz,hz,E.move,E.pair,E.pair,Matrix.mulVec_add,Matrix.mulVec_sub,
    add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_add,dotProduct_sub,dotProduct_sub]
  ring

theorem hermitian (v w) : R.space.B v (R.space.J w) =
    E.frame.top v ⬝ᵥ star (E.frame.top w) - E.frame.bottom v ⬝ᵥ star (E.frame.bottom w) := by
  obtain ⟨x,y,rfl⟩ := E.decompose v
  obtain ⟨z,t,rfl⟩ := E.decompose w
  let D := nativeFrame u.frame.native
  have hz (r s) : R.space.B (E.e r).val (R.space.J (E.e s).val) = 0 :=
    D.null _ (E.e r).prop _ (D.stable _ (E.e s).prop)
  have hm := E.metric
  unfold ClassicalSpace.h at hm
  rw [E.top,E.top,E.bottom,E.bottom,map_add,LinearMap.add_apply,map_add R.space.J,
    R.space.comm,map_add,map_add,R.space.B_L,hz,hz,E.move,hm,hm,star_add,star_sub,
    add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_add,dotProduct_sub,dotProduct_sub]
  ring

end Basis

end BMSZ.Theory.SiegelWitt
