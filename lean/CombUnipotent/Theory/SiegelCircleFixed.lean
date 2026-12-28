import CombUnipotent.Theory.SiegelCircleWords

/-! # The same circle sign on the vacuum and every creation operator -/

noncomputable section

namespace BMSZ.Theory.SiegelCircle
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] {P : ClassicalSpace V} {Q : ClassicalSpace W}
  {hd : P.IsHoweDual Q} {l : ℕ} (D : Adapted (P.howeSpace Q hd) l)

/-- The scalar $z$ acts in the creation space, and $z^2$ on the vacuum. -/
structure Acts (T : Implementer l) (z : ℂ) : Prop where
  vacuum : T.op (Vacuum.vector l) = z^2 • Vacuum.vector l
  raises : ∀ w ∈ P.creation Q, ∀ x, T.op (op D w x) = z • op D w (T.op x)

variable {D} {T : Implementer l} {z : ℂ}

theorem power (a : Acts D T z) {n : ℕ} {x : Model l} (hx : Word D n x) :
    T.op x = z ^ (n+2) • x := by
  induction hx with
  | empty => exact a.vacuum
  | @cons w hw n x _ ih =>
    rw [a.raises w hw,ih,map_smul,smul_smul,Nat.succ_add,pow_succ' _ (n+2)]

theorem orthogonal (a : Acts D T z) {n : ℕ} {x : Model l} (hx : Word D n x)
    (hn : z ^ (n+2) ≠ 1) {y : Model l} (hy : T.op y = y) :
    Heisenberg.pairing x y = 0 := by
  have h := T.iso x y
  rw [power a hx,hy,pairing_wave,pairing_wave,map_smul,inner_smul_right] at h
  rw [pairing_wave]
  exact (mul_eq_zero.mp (show (z ^ (n+2) - 1) * _ = 0 by rw [sub_mul,one_mul,h,sub_self]))
    |>.resolve_left (sub_ne_zero.mpr hn)

variable (D)
open scoped InnerProductSpace

theorem no_fixed (y : Model l)
    (h : ∀ z : ℂ, conj z * z = 1 → ∃ T : Implementer l, Acts D T z ∧ T.op y = y) : y = 0 := by
  have hp (x : Model l) (hx : x ∈ words D) : Heisenberg.pairing x y = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,hx⟩ := hx
      obtain ⟨z,hz,hn⟩ := Moment.Fock.phase_nontrivial (n+2) (by omega)
      obtain ⟨T,hT,hy⟩ := h z hz
      exact orthogonal hT hx hn hy
    | zero => simp [pairing_wave]
    | add x z _ _ h₁ h₂ =>
      simp only [pairing_wave] at *
      rw [map_add,inner_add_right,h₁,h₂,add_zero]
    | smul c x _ hx =>
      simp only [pairing_wave] at *
      rw [map_smul,inner_smul_right,hx,mul_zero]
  have ht : Continuous (fun x : Model l ↦ Heisenberg.pairing x y) := by
    simp_rw [pairing_wave]
    exact continuous_const.inner wave_cont
  have h0 : Heisenberg.pairing y y = 0 := closure_minimal (fun _ hx ↦ hp _ hx)
    (isClosed_eq ht (continuous_const (y := (0:ℂ)))) (dense D y)
  apply pairing_eq
  intro w
  rw [pairing_wave,pairing_wave,map_zero]
  rw [pairing_wave,inner_self_eq_zero] at h0
  rw [h0]

end BMSZ.Theory.SiegelCircle
