import CombUnipotent.Orbit.Eigenflag.GraphPerp
import CombUnipotent.Orbit.Eigenflag.MiddleMinors
import CombUnipotent.Orbit.LeviMaximum

/-! # Transporting ranks in the polynomial plane chart -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

/-- The ith power on the moving middle, transported between
fixed spaces. The projected entries are polynomial. -/
def graph_middle (C : ClassicalSpace V) (h : quotient_section P r)
    (w : P →ₗ[ℂ] V ⧸ P) (Y : Module.End ℂ V) (i : ℕ) :
    C.B.orthogonal P →ₗ[ℂ] V ⧸ P :=
  middle_map C P ((1-graph_lift h w) * Y^i * (1+graph_contra C h w))

theorem graph_middle_rank (C : ClassicalSpace V) (h : quotient_section P r)
    (w : P →ₗ[ℂ] V ⧸ P) (Y : Module.End ℂ V) (i : ℕ) :
    finrank ℂ (range (graph_middle C h w Y i)) = residualRank C Y (graph_plane h w) i := by
  let M := (1-graph_lift h w) * Y^i * (1+graph_contra C h w)
  have hm := middle_rank C M P 1
  rw [residualRank,pow_one] at hm
  refine hm.trans ?_
  rw [residualRank,← modDim_equiv (flatten_graph h w) _ (graph_plane h w),
    flatten_plane,graph_perp,← Submodule.map_comp,← Submodule.map_comp]
  rfl

omit [FiniteDimensional ℂ V] in
theorem graph_zero (h : quotient_section P r) : graph_plane h 0 = P := by
  rw [graph_plane,map_zero,add_zero]
  exact Submodule.map_id _

/-- At the origin the fixed-space map is the original one. -/
theorem graph_middle_zero (C : ClassicalSpace V) (h : quotient_section P r)
    (T : Module.End ℂ V) (i : ℕ) :
    graph_middle C h 0 T i = middle_map C P (T^i) := by
  rw [graph_middle,map_zero,map_zero,sub_zero,add_zero,one_mul,mul_one]

end BMSZ.Orbit.Eigenflag
