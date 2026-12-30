import CombUnipotent.Orbit.Eigenflag.GraphBaseChange
import CombUnipotent.Orbit.Eigenflag.CommonSection

/-! # Evaluating the completed fixed quotient on a transverse slice -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {R A ι : Type*} [CommRing R] [CommRing A] [Finite ι]
    {v : A →+* (ι → R)} {g : R →+* A} {s : R} {z : A} {n : ℕ} {J : Ideal A}

/-- Even if the fixed ideal is not saturated, the quotient splits over
any field where the distinguished scalar survives. -/
theorem cartan_base_change (hg : common_section v g) (hz : g s = z)
    (hb : power_bound v z n) (hj : J ≤ RingHom.ker v)
    (hr : ∀ a, v a = 0 → z ^ (n + n) * a ∈ J)
    (K : Type*) [Field K] [Algebra R K] (hs : algebraMap R K s ≠ 0) :
    letI := ((Ideal.Quotient.mk J).comp g).toAlgebra
    ∃ e : K ⊗[R] (A ⧸ J) ≃ₐ[K] (ι → K), ∀ a i,
      e (1 ⊗ₜ[R] Ideal.Quotient.mk J a) i = algebraMap R K (v a i) := by
  let := ((Ideal.Quotient.mk J).comp g).toAlgebra
  let f : (A ⧸ J) →ₐ[R] (ι → R) :=
    { Ideal.Quotient.lift J v (fun _ h ↦ hj h) with
      commutes' := fun r ↦ funext (hg r) }
  have hker (x : A ⧸ J) (hx : f x = 0) : ∃ m : ℕ, s ^ m • x = 0 := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨n+n,?_⟩
    rw [Algebra.smul_def,map_pow]
    change (Ideal.Quotient.mk J (g s)) ^ _ * _ = _
    rw [hz,← map_pow,← map_mul,Ideal.Quotient.eq_zero_iff_mem]
    exact hr a hx
  have hc (y : ι → R) : ∃ x, f x = s ^ n • y := by
    obtain ⟨a,ha⟩ := hb y
    refine ⟨Ideal.Quotient.mk J a,?_⟩
    have he : v z = algebraMap R (ι → R) s := by rw [← hz]; exact funext (hg s)
    rw [he,← map_pow,← Algebra.smul_def] at ha
    exact ha
  obtain ⟨e,he⟩ := graph_base_change K f hs hker n hc
  exact ⟨e,fun a ↦ he (Ideal.Quotient.mk J a)⟩

end BMSZ.Orbit.Eigenflag
