import CombUnipotent.Orbit.Eigenflag.CokernelLength

/-! # Exchange two injections with the same power in both orders -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open BMSZ.AC.Orbit

variable {R L M N : Type} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (S : Submonoid R)

theorem cokernel_length_power (f : Module.End R M) (hf : Function.Injective f) (n : ℕ) :
    cokernel_length S (f ^ (n + 1)) = (↑n + 1) * cokernel_length S f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change cokernel_length S (f.comp (f ^ (n + 1))) = _
    rw [cokernel_length_comp S _ _ hf,ih,Nat.cast_succ]
    simp only [add_mul,one_mul]

/-- Going once in either direction gives the same total quotient
length. Positive finite multiples can be cancelled even at infinity. -/
theorem cokernel_length_exchange (f : L →ₗ[R] M) (g : M →ₗ[R] L) (u : Module.End R L)
    (v : Module.End R M) (n : ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hl : g.comp f = u ^ (n + 1)) (hr : f.comp g = v ^ (n + 1)) :
    cokernel_length S u = cokernel_length S v := by
  apply (ENat.mul_right_strictMono (a := (n : ℕ∞) + 1) (by simp) (by simp)).injective
  change (_ : ℕ∞) * _ = _ * _
  rw [← cokernel_length_power S u hu,← cokernel_length_power S v hv,
    ← hl,← hr,cokernel_length_comp S f g hg,cokernel_length_comp S g f hf,add_comm]

end BMSZ.Orbit.Eigenflag
