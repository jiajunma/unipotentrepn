import CombUnipotent.Orbit.Eigenflag.GraphProductQuotient
import CombUnipotent.Orbit.Eigenflag.ScalarLength
import CombUnipotent.Orbit.Eigenflag.UniformPower

/-! # Specialization length of a bounded subring of a product of graphs -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {R D : Type} [CommRing R] [CommRing D]
  {s : R} {t : D} {r n : ℕ} {p : Ideal R} {v : R →+* (Fin r → D)} {q : D →+* R ⧸ p}

/-- If a bounded lattice in a product of r graphs has a common
reduced special fibre, its full special fibre has length r there. -/
theorem graph_product_length [IsDomain D] [p.IsPrime]
    (hi : Function.Injective v) (hb : power_bound v s n)
    (hs : ∀ i, v s i = t) (ht : t ≠ 0) (hc : ∀ a i, q (v a i) = Ideal.Quotient.mk p a)
    (hk : ∀ y, q y = 0 ↔ t ∣ y) :
    Module.length (Localization.AtPrime p)
      (LocalizedModule p.primeCompl (R ⧸ Ideal.span {s})) = r := by
  let := Module.compHom (Fin r → D) v
  let f : R →ₗ[R] (Fin r → D) :=
    { toFun := v
      map_add' := map_add v
      map_smul' := map_mul v }
  have hinj : Function.Injective (fun y : Fin r → D ↦ s • y) := by
    intro x y h
    funext i
    have hi' : v s i * x i = v s i * y i := congrFun h i
    rw [hs] at hi'
    exact mul_left_cancel₀ ht hi'
  have hd (y : Fin r → D) : ∃ a, f a = s ^ n • y := by
    obtain ⟨a,ha⟩ := hb y
    change ∃ a, v a = v (s ^ n) * y
    exact ⟨a,by rw [map_pow,ha]⟩
  obtain ⟨F,hF,hk'⟩ := graph_product_quotient hs hc hk
  rw [← scalar_length,lattice_length p.primeCompl f hi hinj hd,
    scalar_length_of_quotient p.primeCompl F hF hk',residue_sum_length]

end BMSZ.Orbit.Eigenflag
