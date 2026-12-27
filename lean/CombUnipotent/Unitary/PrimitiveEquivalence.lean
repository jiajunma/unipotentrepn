import CombUnipotent.Unitary.HermitianHead

/-! # Extension of primitive isometries along all Jordan strings -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace Isometry
open Hermitian
open Jordan HalfFlag
variable {m : ℕ} [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The isometry conditions on a generating space at every length,
before the change of basis correcting the off-diagonal terms. -/
structure Primitive (Q : Hermitian V) (R : Hermitian W)
    (T : Module.End ℂ V) (N : Module.End ℂ W) (f : V ≃ₗ[ℂ] W) where
  H : ℕ → Submodule ℂ V
  heads : ∀ n, Head T n (H n)
  commute : ∀ x, N (f x) = f (T x)
  pairing : ∀ n (x y : H n), R.B (f ((T^n) x)) (f y) = Q.B ((T^n) x) y

theorem extend (X : Adjoint Q T) (Y : Adjoint R N)
    (ht : T^m = 0) (hn : N^m = 0) (hp : ∀ i, X.pair i = Y.pair i) :
    ∃ f, Nonempty (Primitive Q R T N f) := by
  choose H hh using exists_head T
  choose K hk using exists_head N
  have he (i : ℕ) :
      ∃ e, Preserves (onSub (X.form i) (H i)) (onSub (Y.form i) (K i)) e :=
    (classify (head_regular X (hh i)) (head_regular Y (hk i))).mpr
      ((head_indices X (hh i)).trans ((hp i).trans (head_indices Y (hk i)).symm))
  choose e hy using he
  let A : Match T N := ⟨H,K,hh,hk,e⟩
  obtain ⟨f,hf,hb⟩ := A.extend ht hn
  refine ⟨f,⟨⟨H,hh,hf,?_⟩⟩⟩
  intro n x y
  have hw : (N^n) (f x) = f ((T^n) x) :=
    intertwine_pow (f := f.toLinearMap) hf n x
  have hb' (x : H n) : f x = e n x := hb n x
  rw [← hw,hb',hb']
  exact hy n x y

theorem of_read (X : Adjoint Q T) (Y : Adjoint R N)
    (ht : T^m = 0) (hn : N^m = 0) (he : X.read m = Y.read m) :
    ∃ f, Nonempty (Primitive Q R T N f) := by
  refine extend X Y ht hn (fun i ↦ ?_)
  rw [← X.read_value ht i,← Y.read_value hn i,he]

end Isometry

end BMSZ.TypeA.Induction
