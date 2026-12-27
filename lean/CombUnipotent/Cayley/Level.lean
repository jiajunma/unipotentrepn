import CombUnipotent.Cayley.Crest
import CombUnipotent.Moment.Family

/-! # Transformed highest vectors in the kernel and image filtration -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Block
open StringSpace

variable {n : ℕ}

/-- The odd operator does not depend on the multiplicity form. -/
def T (n : ℕ) : Module.End ℂ (Fin (n+1) → V) := odd (neutral n) (shift n) (lowering n)

variable (D : ClassicalSpace V) [FiniteDimensional ℂ V]

def u (n : ℕ) := change (lowering (V := V) n) (standard D n).lowering

theorem power (k : ℕ) (v : Fin (n+1) → V) :
    (T n ^ k) (u D n v) = u D n ((imaginary (shift n) ^ k) v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
    exact intertwine (standard D n).ef (standard D n).hf (standard D n).lowering _

include D in
theorem killed (n : ℕ) : T (V := V) n ^ (n+1) = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (u D n).surjective v
  have h : (shift n ^ (n+1)) w = 0 := funext fun j ↦ Moment.Strings.no_room w j (by omega)
  rw [power,imaginary,smul_pow,LinearMap.smul_apply,h,smul_zero,map_zero,LinearMap.zero_apply]

theorem u_first (x : V) : u D n (slot 0 x) = crest n x := rfl

include D in
theorem belongs (n : ℕ) (x : V) : crest n x ∈ Orbit.level (T n) n := by
  rw [← u_first D]
  constructor
  · change T n (u D n (slot 0 x)) = 0
    rw [← pow_one (T n),power,pow_one,imaginary,LinearMap.smul_apply,StringSpace.first,
      smul_zero,
      map_zero]
  · have hh : slot (0:Fin (n+1)) x ∈ range (imaginary (shift n) ^ n) := by
      rw [imaginary,smul_pow,range_smul _ _ (pow_ne_zero _ I_ne_zero)]
      exact ⟨slot (Fin.last n) x,ends _ _⟩
    obtain ⟨y,hy⟩ := hh
    exact ⟨u D n y,by rw [power,hy]⟩

omit [FiniteDimensional ℂ V] in
theorem injective (n : ℕ) : Function.Injective (crest (V := V) n) := by
  intro x y h
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simpa [coords,alpha,hn] using congrFun h 0

end Block

end BMSZ.Cayley
