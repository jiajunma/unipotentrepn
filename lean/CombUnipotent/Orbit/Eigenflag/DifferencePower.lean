import CombUnipotent.Orbit.Eigenflag.ProductIdeal
import CombUnipotent.Orbit.Eigenflag.DifferenceAtFixed
import CombUnipotent.Orbit.Eigenflag.DifferenceAtMoved
import CombUnipotent.Orbit.Eigenflag.UniformPower

/-! # Carrying the ideal of differences across a finite comparison -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*}

/-- Two copies of the power bound clear a multiple of any difference relation. -/
theorem difference_power {f : A →+* B} {s : A} {n : ℕ} {e : A →+* A} {u : B →+* B}
    (hf : power_bound f s n) (hs : e s = s) (he : ∀ a, f (e a) = u (f a))
    {b : B} (hb : b ∈ difference_ideal u) :
  ∀ c : B, ∃ a ∈ difference_ideal e, f a = f s ^ (n+n) * (c * b) := by
  have hu : u (f s) = f s := by rw [← he, hs]
  unfold difference_ideal at hb
  induction hb using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      intro c
      obtain ⟨a, ha⟩ := hf c
      obtain ⟨z, hz⟩ := hf y
      refine ⟨a * (z - e z), (difference_ideal e).mul_mem_left a (difference_mem e z), ?_⟩
      rw [map_mul, ha, map_sub, he, hz, map_mul, map_pow, hu, ← mul_sub, pow_add]
      ac_rfl
  | zero =>
      intro c
      exact ⟨0, (difference_ideal e).zero_mem, by simp⟩
  | add x y _ _ ih ik =>
      intro c
      obtain ⟨a1, ha1, hfa1⟩ := ih c
      obtain ⟨a2, ha2, hfa2⟩ := ik c
      refine ⟨a1 + a2, (difference_ideal e).add_mem ha1 ha2, ?_⟩
      rw [map_add, hfa1, hfa2, mul_add, mul_add]
  | smul t x _ ih =>
      intro c
      rw [smul_eq_mul, ← mul_assoc c t x]
      exact ih (c * t)

end BMSZ.Orbit.Eigenflag
