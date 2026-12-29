import CombUnipotent.Cartans.RealParameterCopies

/-!
# Coefficients in the integral Verma block

Here G is the integral Weyl group, H the ambient Weyl group. The left action
is by H, the coherent action is by G with the inverse in Counting (3.6).
Only the Verma vectors in one root-lattice block are required.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Representation Wall
open scoped Classical

variable {G H I K V W : Type} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ H W} {τ : Representation ℂ G W}

/-- The part of the Verma basis indexed by the integral subgroup. The target
can have further blocks. The coefficient at the identity normalizes the embedding. -/
structure Verma (σ : Representation ℂ H W) (τ : Representation ℂ G W) where
  incl : G →* H
  M : G → W
  first : W →ₗ[ℂ] ℂ
  delta (g : G) : first (M g) = if g = 1 then 1 else 0
  left (u g : G) : σ (incl u) (M g) = M (u * g)
  right (u g : G) : τ u (M g) = M (g * u⁻¹)

namespace Verma

variable [Fintype G] (D : Verma σ τ) (ρ : Representation ℂ G V)
  (c : Basis K ℂ W)

/-- Membership in the integral summand, for instance by Counting 3.5. -/
def inBlock (z : W) : Prop := ∃ a : G → ℂ, z = ∑ g, a g • D.M g

/-- Coefficients of the Verma vectors in the simple basis, in the order
needed for the adjoints of the projective functors. -/
def test (y : K) : V →ₗ[ℂ] V := ∑ g, c.coord y (D.M g) • ρ g

theorem test_apply (y : K) (v : V) :
    D.test ρ c y v = ∑ g, c.coord y (D.M g) • ρ g v := by
  simp only [test, LinearMap.sum_apply, LinearMap.smul_apply]

/-- An intertwiner for each functional on the real coherent module. -/
def coefficient (f : V →ₗ[ℂ] ℂ) : ρ.IntertwiningMap τ where
  toLinearMap :=
    { toFun := fun x ↦ ∑ g, f (ρ g x) • D.M g
      map_add' := by
        intro x y
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        simp only [map_smul, smul_assoc, Finset.smul_sum, RingHom.id_apply] }
  isIntertwining' := by
    intro h
    apply LinearMap.ext
    intro x
    change (∑ g, f (ρ g (ρ h x)) • D.M g) = τ h (∑ g, f (ρ g x) • D.M g)
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
    simp only [Equiv.coe_mulRight, map_smul, D.right, mul_inv_cancel_right, map_mul]
    rfl

theorem first_coefficient (f : V →ₗ[ℂ] ℂ) (x : V) :
    D.first (D.coefficient ρ f x) = f x := by
  change D.first (∑ g, f (ρ g x) • D.M g) = _
  simp [map_sum, D.delta]

/-- A simple coordinate on the output is the functional applied to a test. -/
theorem coordinate (f : V →ₗ[ℂ] ℂ) (x : V) (y : K) :
    c.coord y (D.coefficient ρ f x) = f (D.test ρ c y x) := by
  change c.coord y (∑ g, f (ρ g x) • D.M g) = _
  simp only [D.test_apply, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- All maps together are injective. There is one copy per real basis vector. -/
def copies [Finite I] (b : Basis I ℂ V) : Copies ρ τ where
  E := I
  part i := D.coefficient ρ (b.coord i)
  separates x y h := by
    apply b.repr.injective
    ext i
    exact (D.first_coefficient ρ (b.coord i) x).symm.trans
      ((congrArg D.first (h i)).trans (D.first_coefficient ρ (b.coord i) y))

/-- Moving from the right test to left coefficients on a single Verma vector. -/
theorem test_verma (y : K) (v : G) :
    D.test τ c y (D.M v) =
      ∑ u, c.coord y (σ (D.incl u⁻¹) (D.M v)) • D.M u := by
  rw [D.test_apply]
  refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft v)) _ _ fun g ↦ ?_
  rw [D.right, D.left]
  simp

/-- The noncommutative change of variables is u = v g⁻¹, hence g = u⁻¹ v. -/
theorem transpose {z : W} (hz : D.inBlock z) (y : K) :
    D.test τ c y z = ∑ u, c.coord y (σ (D.incl u⁻¹) z) • D.M u := by
  obtain ⟨a,rfl⟩ := hz
  simp only [map_sum, map_smul, D.test_verma, Finset.smul_sum, Finset.sum_smul, smul_assoc]
  rw [Finset.sum_comm]

theorem vanish {k y : K} (hk : D.inBlock (c k)) (hy : ¬ reach σ c k y) :
    D.test τ c y (c k) = 0 := by
  rw [D.transpose c hk]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have h : c.coord y (σ (D.incl u⁻¹) (c k)) = 0 := by
    by_contra hn
    exact hy (.single ⟨_,hn⟩)
  rw [h, zero_smul]

/-- Each matched simple detects itself, by the identity coefficient. -/
theorem detects {k : K} (hk : D.inBlock (c k)) : D.test τ c k (c k) ≠ 0 := by
  intro he
  have h := congrArg D.first he
  rw [D.transpose c hk] at h
  simp [D.delta, Basis.coord_apply] at h

end Verma

end BMSZ.Counting.Continuation.AV
