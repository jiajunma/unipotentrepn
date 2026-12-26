import CombUnipotent.Unitary.Read

/-! # The power index inequality on a unitary parabolic fibre -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Finset

open Module LinearMap
open scoped ComplexConjugate
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}
variable {P : Submodule ℂ V} {π : V →ₗ[ℂ] W}
  {X : Adjoint Q T} {Y : Adjoint R N} {xs bs : DualPart}

/-- P is the isotropic space of the GL block. Only the values of π
on its perpendicular are used. They identify the middle quotient
isometrically with W and intertwine the middle action with N. -/
structure Flag (X : Adjoint Q T) (Y : Adjoint R N)
    (P : Submodule ℂ V) (π : V →ₗ[ℂ] W) : Prop where
  isotropic : P ≤ Q.perp P
  stable : ∀ x ∈ P, T x ∈ P
  kernel : ∀ x ∈ Q.perp P, π x = 0 ↔ x ∈ P
  onto : ∀ w, ∃ x ∈ Q.perp P, π x = w
  pairing : ∀ x ∈ Q.perp P, ∀ y ∈ Q.perp P, Q.B x y = R.B (π x) (π y)
  middle : ∀ x ∈ Q.perp P, π (T x) = N (π x)

namespace Flag
variable (D : Flag X Y P π)

include D in
theorem invariant {x : V} (hx : x ∈ Q.perp P) : T x ∈ Q.perp P := by
  intro y hy
  rw [X.adj,hx _ (D.stable _ hy)]

include D in
theorem level {x : V} (hx : x ∈ Q.perp P) (n : ℕ) :
    (T^n) x ∈ Q.perp P ∧ π ((T^n) x) = (N^n) (π x) := by
  induction n with
  | zero => exact ⟨hx,rfl⟩
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_eq_comp,Module.End.mul_eq_comp,comp_apply,comp_apply]
    exact ⟨D.invariant ih.1,by rw [D.middle _ ih.1,ih.2]⟩

include D in
theorem power_value (i j : ℕ) (x : V) (hx : x ∈ Q.perp (P.map (T^i))) :
    (X.form (2*i+j)).val x = (Y.form j).val ((π.comp (T^i)) x) := by
  have hp : (T^i) x ∈ Q.perp P := by
    intro y hy
    rw [X.pow_adj]
    exact hx _ ⟨y,hy,rfl⟩
  obtain ⟨hh,he⟩ := D.level hp j
  rw [Hermitian.val,Hermitian.val,X.shift,X.form_apply,Y.form_apply,D.pairing _ hh _ hp,he]
  rfl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

include D in
theorem index (δ : ℝ) (i j : ℕ) :
    (X.form (2*i+j)).index δ ⊤ ≤
      (Y.form j).index δ ⊤ + finrank ℂ (P.map (T^i)) := by
  obtain ⟨A,_,hd,ha⟩ := (X.form (2*i+j)).index_witness δ ⊤
  let L := Q.perp (P.map (T^i))
  have hu : (X.form (2*i+j)).Definite δ (A ⊓ L) :=
    fun x hx ↦ hd x hx.1
  have hv := hu.bound (show A ⊓ L ≤ L from inf_le_right)
  have hw := Hermitian.monotone (S := L) (A := ⊤) δ (π.comp (T^i))
    (fun _ _ ↦ trivial) (D.power_value i j)
  have hs : finrank ℂ A ≤ finrank ℂ (P.map (T^i)) + finrank ℂ (A ⊓ L : Submodule ℂ V) :=
    Q.perp_bound A _
  omega

theorem bounds (hb : HasColumns (T.restrict D.stable) bs) (i j : ℕ) :
    X.total (2*i+j) ≤ addPair (Y.total j) (ranks bs i) := by
  have hs := (HalfFlag.restrict_rank D.stable i).trans (hb i)
  rw [show ranks bs i = finrank ℂ (P.map (T^i)) from hs.symm]
  exact ⟨D.index 1 i j,D.index (-1) i j⟩

end Flag

end BMSZ.TypeA.Induction
