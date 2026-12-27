import CombUnipotent.Analysis.CartanLieMatrix

/-!
# Matrix radial integration from a linear Cartan basis

The coordinates refer only to endomorphisms of the defining space.
There are no input topologies, derivatives or exponentials on the Lie algebra.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

open scoped Matrix.Norms.Operator
open Tangent

variable [FiniteDimensional ℂ V] {R : Signature} {H : Seed C R} {m : ℕ}

/-- Algebraic coordinates on the real Lie algebra. -/
structure Basis (H : Seed C R) (m : ℕ) where
  e : Space R m ≃ₗ[ℝ] real C
  fixed : ∀ w, C.theta (e w).val = (e w).val ↔ w ∈ Tangent.compact R m
  diag : ∀ t i, (e (axis R m t)).val (H.D.b i) =
    (Weights.axis t (H.spectrum.enum i) : ℂ) • H.D.b i
  weights : ∀ t w, (e w).val * H.scale t = H.scale t * (e (action R m t w)).val

namespace Basis

variable {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
    (A : Basis H m) (hn : M.Native)

def embed : Space R m →ₗ[ℝ] Mat V :=
  (matrices C).toLinearMap.comp ((real C).subtype.comp A.e.toLinearMap)

theorem embed_apply (w : Space R m) : A.embed w = matrices C (A.e w).val := rfl

def frame : Frame R m M.compact (Mat V) where
  ρ := mat M
  continuous := mat_cont M hn
  faithful := mat_injective M
  Φ := A.embed
  inj := (matrices C).injective.comp (Subtype.val_injective.comp A.e.injective)
  span g := by
    let v : real C := ⟨_,difference M g⟩
    refine ⟨A.e.symm v,?_⟩
    rw [embed_apply,A.e.apply_symm_apply]
    exact map_sub (matrices C) (op M g) (op M g⁻¹)
  skew k := by
    let v : real C := ⟨_,difference M k⟩
    refine ⟨A.e.symm v,(A.fixed _).mp ?_,?_⟩
    · rw [A.e.apply_symm_apply]
      exact compact_difference M k
    · rw [embed_apply,A.e.apply_symm_apply]
      exact map_sub (matrices C) (op M k) (op M (k:G)⁻¹)
  stable k w := by
    let v : real C := ⟨_,conjugate M (k:G) (A.e w).property⟩
    refine ⟨A.e.symm v,?_⟩
    rw [embed_apply,A.e.apply_symm_apply]
    change matrices C (op M (k:G)⁻¹ * (A.e w).val * op M k) = _
    rw [map_mul,map_mul]
    rfl

theorem exponentiates : (A.frame M hn).Exponentiates := by
  intro w hw
  exact exp_mem M (A.e w).property ((A.fixed _).mpr hw)

omit [FiniteDimensional ℂ V] in
theorem op_radial (H : Seed C R) (t : Coord R.rank) :
    op M (H.radial M t) = H.scale t := by
  change (M.rep (M.rep.symm _)).val.toLinearMap = _
  rw [M.rep.apply_symm_apply]
  rfl

theorem scales : (A.frame M hn).Scales (H.radial M) := by
  intro t w
  change matrices C (A.e w).val * matrices C (op M (H.radial M t)) =
    matrices C (op M (H.radial M t)) * matrices C (A.e (action R m t w)).val
  rw [← map_mul,← map_mul,op_radial,A.weights]

theorem isAxis : (A.frame M hn).IsAxis (H.radial M) := by
  constructor
  · intro t u
    rw [Seed.radial,H.axis_additive,map_mul]
    rfl
  intro t
  change matrices C (op M (H.radial M t)) =
    NormedSpace.exp (matrices C (A.e (axis R m t)).val)
  rw [op_radial]
  refine Eq.trans ?_ (ex_map (matrices C) (A.e (axis R m t)).val)
  apply congrArg (matrices C)
  apply H.D.b.ext
  intro i
  rw [H.scale_basis,ex_scalar _ _ _ _ (A.diag t i)]
  rfl

open MeasureTheory

def haar [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (hf : R.Fits C) (dg : Measure G) [dg.IsHaarMeasure] :
    Symplectic.Formula R (M.coord R hf) dg :=
  (A.frame M hn).formula (A.exponentiates M hn) (A.isAxis M hn) (A.scales M hn) hf hn dg

end Basis
end BMSZ.Analysis.Polar.Lie
