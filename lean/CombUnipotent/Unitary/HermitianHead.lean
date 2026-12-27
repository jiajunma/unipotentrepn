import CombUnipotent.Unitary.HermitianClass
import CombUnipotent.Orbit.JordanSimilarity

/-! # The primitive Hermitian space on any Jordan head -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace Isometry
open Hermitian
open Jordan
variable {n m : ℕ} {P : Submodule ℂ V}
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

def onSub (Q : Hermitian V) (P : Submodule ℂ V) : Hermitian P where
  B x y := Q.B x y
  add x y z := Q.add x y z
  smul c x y := Q.smul c x y
  herm x y := Q.herm x y

theorem primitive_rad (X : Adjoint Q T) (n : ℕ) :
    (X.form n).rad (ker (T^(n+1))) = lower T n :=
  Submodule.ext (X.rad_iff n)

theorem in_lower (X : Adjoint Q T) (h : Head T n P) {x : V}
    (hx : x ∈ ker (T^(n+1))) (hz : ∀ y : P, Q.B ((T^n) x) y = 0) :
    x ∈ lower T n := by
  rw [← primitive_rad X]
  refine ⟨hx,?_⟩
  rw [← h.cover,perp_sup]
  constructor
  · intro y hy
    rw [← primitive_rad X] at hy
    exact (X.form n).swap_zero (hy.2 x hx)
  · exact fun y hy ↦ hz ⟨y,hy⟩

theorem head_regular (X : Adjoint Q T) (h : Head T n P) :
    Regular (onSub (X.form n) P) := by
  intro x hx
  apply Subtype.ext
  exact (Submodule.disjoint_def.mp h.disjoint) x
    (in_lower X h (h.le x.property) hx) x.property

theorem head_indices (X : Adjoint Q T) (h : Head T n P) :
    (onSub (X.form n) P).indices ⊤ = X.pair n := by
  let F := onSub (X.form n) P
  have hb (δ : ℝ) : F.index δ ⊤ ≤ (X.form n).index δ (ker (T^(n+1))) :=
    monotone δ P.subtype (fun x _ ↦ h.le x.property) (fun _ _ ↦ rfl)
  have hr := F.index_rank ⊤
  rw [(head_regular X h).rad,finrank_bot,add_zero,finrank_top] at hr
  have hp : F.index 1 ⊤ ≤ (X.pair n).1 := hb 1
  have hn : F.index (-1) ⊤ ≤ (X.pair n).2 := hb (-1)
  have hi := X.pair_size n
  have hh := h.dim
  exact Prod.ext (show F.index 1 ⊤ = (X.pair n).1 by omega)
    (show F.index (-1) ⊤ = (X.pair n).2 by omega)

end Isometry

end BMSZ.TypeA.Induction
