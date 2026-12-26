import CombUnipotent.Unitary.PowerForm
import CombUnipotent.Orbit.PrimitiveRank

/-! # Primitive signatures for a self-adjoint unitary nilpotent -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Finset

open Module LinearMap
open scoped ComplexConjugate
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace Adjoint
variable [FiniteDimensional ℂ V] (h : Adjoint Q T)

theorem rad_iff (n : ℕ) (x : V) :
    x ∈ (h.form n).rad (ker (T^(n+1))) ↔ (T^n) x ∈ level T (n+1) := by
  rw [Hermitian.rad,Submodule.mem_inf,level,Submodule.mem_inf,mem_ker,
    ← h.perp_kernel (n+1),mem_ker]
  rw [show (T^(n+1)) x = T ((T^n) x) by rw [pow_succ',Module.End.mul_eq_comp]; rfl]
  rfl

theorem ker_le_rad (n : ℕ) : ker (T^n) ≤ (h.form n).rad (ker (T^(n+1))) := by
  intro x hx
  rw [h.rad_iff,mem_ker.mp hx]
  exact Submodule.zero_mem _

/- The remainder adapts Orbit/PrimitiveRank to the self-adjoint power forms. -/
theorem map_rad (n : ℕ) :
    ((h.form n).rad (ker (T^(n+1)))).map (T^n) = level T (n+1) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩; exact (h.rad_iff _ _).mp hx
  · intro hy
    obtain ⟨x,rfl⟩ := image_pow_le T (Nat.le_succ n) hy.2
    exact ⟨x,(h.rad_iff _ _).mpr hy,rfl⟩

theorem dim_rad (n : ℕ) :
    finrank ℂ ((h.form n).rad (ker (T^(n+1)))) = finrank ℂ (ker (T^n)) + column T (n+1) := by
  have he := Parabolic.dim_image ((h.form n).rad (ker (T^(n+1)))) (T^n)
  rw [h.map_rad,inf_eq_left.mpr (h.ker_le_rad n),add_comm] at he
  exact he.symm

/-- Positive and negative indices of the primitive form on the kernel. -/
def pair (h : Adjoint Q T) (n : ℕ) : Signs := (h.form n).indices (ker (T^(n+1)))

def total (h : Adjoint Q T) (n : ℕ) : Signs := (h.form n).indices ⊤

theorem total_size (n : ℕ) : (h.total n).1 + (h.total n).2 = powerRank T n := by
  have he := (h.form n).index_rank ⊤
  rw [h.rad_top,finrank_top] at he
  exact Nat.add_right_cancel (he.trans (T^n).finrank_range_add_finrank_ker.symm)

theorem pair_size (n : ℕ) :
    (h.pair n).1 + (h.pair n).2 + column T (n+1) = column T n := by
  have he := (h.form n).index_rank (ker (T^(n+1)))
  rw [h.dim_rad] at he
  have h₁ := (T^n).finrank_range_add_finrank_ker
  have h₂ := (T^(n+1)).finrank_range_add_finrank_ker
  have hr := rank_step T n
  unfold powerRank at hr
  simp only [pair,Hermitian.indices]
  omega

/-- On im T the form of degree n pulls back to the full form of degree n+2. -/
theorem indices_range (n : ℕ) : (h.form n).indices (range T) = h.total (n+2) := by
  have he (v : V) : (h.form (n+2)).val v = (h.form n).val (T v) :=
    congrArg Complex.re (by simpa only [mul_one,add_comm 2 n,pow_one] using h.shift 1 n v v)
  exact Prod.ext (Hermitian.pullback 1 T he).symm (Hermitian.pullback (-1) T he).symm

theorem total_step (n : ℕ) :
    h.total n = h.pair n + h.total (n+2) + SYD.eqPair (column T (n+1)) := by
  rw [← h.indices_range,total,pair]
  apply Hermitian.orthogonal_indices (h.stable n) le_top le_top
  · rw [h.rad_top]; exact h.dim_rad n
  · have ht := (h.form n).index_rank (range T)
    have hi := h.indices_range n
    have hr := h.total_size (n+2)
    rw [← hi,Hermitian.indices] at hr
    have he := rank_step T (n+1)
    change powerRank T (n+1) = column T (n+1) + powerRank T (n+2) at he
    have ha := (T^(n+1)).finrank_range_add_finrank_ker
    rw [h.dim_rad,h.rad_top,finrank_top]
    simp only [powerRank] at hr he
    omega

end Adjoint

end BMSZ.TypeA.Induction
