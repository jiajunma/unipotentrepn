import CombUnipotent.Orbit.Eigenflag.GraphProductLength
import Mathlib.Data.Fintype.BigOperators

/-! # Length of a module embedded in a finite product with bounded quotient -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
variable {R D M ι : Type} [CommRing R] [CommRing D] [AddCommGroup M] [Module R M]

/-- Retain the actual source module when comparing its length with the product. -/
theorem lattice_product_length [IsDomain D] {p : Ideal R} [p.IsPrime] {s : R} {t : D} {r n : ℕ}
    {v : R →+* (Fin r → D)} {q : D →+* R ⧸ p}
    (f : M →+ (Fin r → D)) (hi : Function.Injective f)
    (hf : ∀ a : R, ∀ x i, f (a • x) i = v a i * f x i)
    (hb : ∀ y, ∃ x, f x = v s ^ n * y)
    (hs : ∀ i, v s i = t) (ht : t ≠ 0)
    (hc : ∀ a i, q (v a i) = Ideal.Quotient.mk p a) (hk : ∀ y, q y = 0 ↔ t ∣ y) :
  cokernel_length p.primeCompl (algebraMap R (Module.End R M) s) = r := by
  let := Module.compHom (Fin r → D) v
  let F : M →ₗ[R] (Fin r → D) :=
    { toFun := f
      map_add' := map_add f
      map_smul' := by intro a x; exact funext (hf a x) }
  have hinj : Function.Injective (fun y : Fin r → D ↦ s • y) := by
    intro x y h
    funext i
    have hi' : v s i * x i = v s i * y i := congrFun h i
    rw [hs] at hi'
    exact mul_left_cancel₀ ht hi'
  have hd (y : Fin r → D) : ∃ x, F x = s ^ n • y := by
    obtain ⟨x, hx⟩ := hb y
    change ∃ x, f x = v (s ^ n) * y
    exact ⟨x, by rw [map_pow, hx]⟩
  obtain ⟨G, hG, hk'⟩ := graph_product_quotient hs hc hk
  rw [lattice_length p.primeCompl F hi hinj hd, scalar_length_of_quotient p.primeCompl G hG hk', residue_sum_length]

end BMSZ.Orbit.Eigenflag
