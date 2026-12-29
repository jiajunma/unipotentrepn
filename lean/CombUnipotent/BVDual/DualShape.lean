import CombUnipotent.BVDual.Stable
import CombUnipotent.AC.Boundary
import CombUnipotent.Orbit.OrthogonalOrbits

/-! # A full complex orbit of the prescribed dimension and parity -/

noncomputable section
namespace BMSZ.Theory.BVDual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalSpace Orbit Orbit.Levi Counting DualPart Module MixedBound GoodOscillator
open scoped Classical

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (P : Central.Parameters D S)
  (h : OrbitInput S.rows (root S.sig.kind))
  (u : OrbitFrame S) (v : Realization S.toClassicalGroup S.dirs)

theorem dual_form (S : Stage) :
    S.space.ε = if Orbit.orthogonal S.sig.kind then 1 else -1 := by
  rw [S.native.matched.eps,Polar.Lie.sign,Polar.Lie.diagonal]
  cases S.sig.kind <;> rfl

theorem row_dimension (S : Stage) : orbitDim S.rows (root S.sig.kind) = S.sig.dim := by
  have he := S.dimension
  cases k : S.sig.kind <;>
    simp only [k,root,orbitDim,Kind.shift,add_zero] at he ⊢
  all_goals
    first
    | apply Nat.cast_injective (R := ℝ)
      rw [Nat.cast_add,Nat.cast_one]
      exact he.symm
    | exact Nat.cast_injective (R := ℝ) he.symm
    | have h' : S.rows.sum = S.sig.dim + 1 := by
        apply Nat.cast_injective (R := ℝ)
        rw [Nat.cast_add,Nat.cast_one]
        linarith
      omega

include h

theorem dual_partition :
    Partition (Orbit.orthogonal S.sig.kind) (bvCols S.rows (root S.sig.kind)) := by
  have hp := bvCols_spec h
  refine ⟨hp.sorted,?_⟩
  have ht := hp.nilParity
  cases k : S.sig.kind <;> rw [k] at ht <;> exact ht

theorem dual_size : (bvCols S.rows (root S.sig.kind)).sum = finrank ℂ S.V :=
  (bvCols_spec h).dimension.trans ((row_dimension S).trans S.dimension_eq.symm)

theorem dual_orbit : (shape S.space (bvCols S.rows (root S.sig.kind))).Nonempty := by
  obtain ⟨x,hx,hc⟩ := (dual_partition h).matrix (C := S.space) (dual_form S) (dual_size h)
  exact ⟨x,hx,hc⟩

theorem dual_closure : shapeClosure S.space (bvCols S.rows (root S.sig.kind)) =
    AC.rankLocus S.space (bvCols S.rows (root S.sig.kind)) := AC.closure_eq (dual_orbit h)

end BMSZ.Theory.BVDual
