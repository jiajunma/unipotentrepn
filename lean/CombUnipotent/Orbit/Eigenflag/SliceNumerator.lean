import CombUnipotent.Orbit.Eigenflag.FlagSlice
import CombUnipotent.Orbit.Eigenflag.NumeratorPolynomial

/-! # A denominator on each noncentral point of the normalized incidence -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {L : Fin k → Dual ℂ V} {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}

variable {s : ℂ} {W : Fin k → V} {p : Brackets V k}

omit [FiniteDimensional ℂ V] in
theorem flag_slice_data [Finite σ] (hz : (x,z) ∈ flag_slice T xs b d L) :
    d.symm z L = 1 ∧ ∃ P,
      incidence C xs k (T + (base_pair b x).1.val) (base_pair b x).2 P ∧
        plane_line P (d.symm z) := by
  obtain ⟨h,hL⟩ := flag_slice_iff.mp hz
  exact ⟨hL,Or.resolve_left h fun e ↦ zero_ne_one (by rw [e] at hL; exact hL)⟩

theorem slice_numerator [Finite σ] (hz : (x,z) ∈ flag_slice T xs b d L) (W : Fin k → V) :
    let q := plane_numerator (T + (base_pair b x).1.val) (base_pair b x).2 xs.length W
    q = q L • d.symm z := by
  obtain ⟨he,P,hi,hp⟩ := flag_slice_data hz
  exact hi.numerator_eq hp he W

theorem slice_pivot [Finite σ]
    (hz : (x,z) ∈ flag_slice T xs b d L) (hs : (base_pair b x).2 ≠ 0) :
    ∃ W : Fin k → V,
      plane_numerator (T + (base_pair b x).1.val) (base_pair b x).2 xs.length W L = 1 := by
  obtain ⟨he,P,hi,hp⟩ := flag_slice_data hz
  obtain ⟨W,hw⟩ := hi.numerator_attained hp he hs
  exact ⟨W,by rw [hw,he]⟩

end BMSZ.Orbit.Eigenflag
