import CombUnipotent.Orbit.Eigenflag.GraphFamily

/-! # A uniform exponent for the reduced special fibre of a graph family -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {A S : Type*} [CommRing A] [CommRing S] {ι : Type*}
  {f : A →+* (ι → S)} {s : A} {n : ℕ} {z : S}

/-- Uniform elimination of denominators before reduction. A single
bound gives an exponent valid for every element of the contraction. -/
theorem graph_scalar_power (hi : Function.Injective f)
    (hb : power_bound f s n) (hs : ∀ i, f s i = z) {x : A}
    (hx : ∀ i, z ∣ f x i) : s ∣ x ^ (n + 1) := by
  choose y hy using hx
  obtain ⟨a,ha⟩ := hb (y ^ (n + 1))
  refine ⟨a,hi ?_⟩
  rw [map_pow,map_mul,ha]
  funext i
  simp only [Pi.pow_apply, Pi.mul_apply, hs, hy, mul_pow]
  rw [pow_succ' z, mul_assoc]

/-- The radical of the scalar ideal can be tested on a single
component when the graphs have the same restriction. -/
theorem graph_scalar_radical (hi : Function.Injective f)
    (hb : power_bound f s n) (hs : ∀ i, f s i = z)
    (hp : (Ideal.span {z} : Ideal S).IsPrime)
    (hc : ∀ x i j, z ∣ f x i - f x j) (i : ι) :
    (Ideal.span {s} : Ideal A).radical =
      (Ideal.span {z}).comap ((Pi.evalRingHom _ i).comp f) := by
  apply le_antisymm
  · rintro x ⟨m,hm⟩
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hm
    change f x i ∈ Ideal.span {z}
    apply hp.mem_of_pow_mem m
    apply Ideal.mem_span_singleton.mpr
    refine ⟨f a i,?_⟩
    rw [← Pi.pow_apply,← map_pow,ha,map_mul,Pi.mul_apply,hs]
  · intro x hx
    change f x i ∈ Ideal.span {z} at hx
    rw [Ideal.mem_span_singleton] at hx
    refine ⟨n+1,Ideal.mem_span_singleton.mpr (graph_scalar_power hi hb hs ?_)⟩
    exact fun j ↦ (dvd_sub_left hx).mp (hc x j i)

end BMSZ.Orbit.Eigenflag
