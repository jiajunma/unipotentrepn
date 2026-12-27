import CombUnipotent.Analysis.CartanTangentArcs

/-! # The angular derivative matrix and its value at the origin -/

noncomputable section
namespace BMSZ.Analysis.Polar.Tangent
open RootDensity Matrix Set

variable {R : Signature} {m : ℕ} {G B : Type*} [Group G] [TopologicalSpace G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] {K : Subgroup G}

namespace Frame
variable {T : Frame R m K B}
  (L : Arc T (left R m)) (D : Arc T (right R m))

def angleMap (x : Angular R m) : Angular R m →ₗ[ℝ] Angular R m where
  toFun v := pair R m (L.derivL x v) (D.derivR x v)
  map_add' := by
    intro u v
    funext i
    rcases i with (a|a)|j <;>
      simp [pair,Arc.derivL,Arc.derivR,mul_add,add_mul]
    ring
  map_smul' := by
    intro c v
    funext i
    rcases i with (a|a)|j <;>
      simp [pair,Arc.derivL,Arc.derivR] <;> ring

def A (x : Angular R m) := LinearMap.toMatrix' (angleMap L D x)

theorem A_apply (x u : Angular R m) :
    A L D x *ᵥ u = pair R m (L.derivL x u) (D.derivR x u) :=
  LinearMap.toMatrix'_mulVec _ _

theorem A_zero : A L D 0 = 1 := by
  apply Matrix.mulVec_injective
  funext w
  rw [A_apply,Arc.derivL_zero,Arc.derivR_zero,pair_zero,one_mulVec]

theorem A_cont : Continuous (A L D) := by
  change Continuous (fun x ↦ (A L D x : Angles R m → Angles R m → ℝ))
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [A,LinearMap.toMatrix'_apply,angleMap,LinearMap.coe_mk,AddHom.coe_mk]
  let u : Angular R m := Pi.single j 1
  have hl (a) := (continuous_apply a).comp (L.continuousL u)
  have hr (a) := (continuous_apply a).comp (D.continuousR u)
  rcases i with (a|a)|j
  · exact continuous_const.mul (hl _)
  · exact hr _
  · exact (hl _).add (hr _)

theorem left_direction (x u : Angular R m) (v : Coord R.rank) :
    leftColumn R m 0 (direction R m (basis R m) (A L D x) (u,v))
      (fun j ↦ L.derivL x u (.inl (.inr j))) = L.derivL x u :=
  left_eq (A_apply L D x u) (L.logL x u).1

theorem right_direction (x u : Angular R m) (v : Coord R.rank) :
    rightColumn R m (direction R m (basis R m) (A L D x) (u,v))
      (fun j ↦ L.derivL x u (.inl (.inr j))) = D.derivR x u :=
  right_eq (A_apply L D x u) (D.logR x u).1

end Frame
end BMSZ.Analysis.Polar.Tangent
