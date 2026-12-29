import CombUnipotent.Orbit.Eigenflag.ResidueSumLength

/-! # Linear description of the product modulo the parameter -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {R D : Type} [CommRing R] [CommRing D]
  {s : R} {t : D} {r n : ℕ} {p : Ideal R} {v : R →+* (Fin r → D)} {q : D →+* R ⧸ p}

/-- Give the product its source-module structure via the
component maps. The common restriction makes the coordinatewise
residue map linear over the source. -/
theorem graph_product_quotient
    (hs : ∀ i, v s i = t) (hc : ∀ a i, q (v a i) = Ideal.Quotient.mk p a)
    (hk : ∀ y, q y = 0 ↔ t ∣ y) :
    letI := Module.compHom (Fin r → D) v
    ∃ F : (Fin r → D) →ₗ[R] (Fin r → R ⧸ p), Function.Surjective F ∧
      ∀ y, F y = 0 ↔ ∃ x, s • x = y := by
  let := Module.compHom (Fin r → D) v
  let F : (Fin r → D) →ₗ[R] (Fin r → R ⧸ p) :=
    { toFun := fun y i ↦ q (y i)
      map_add' := by intro x y; funext i; exact map_add q _ _
      map_smul' := by
        intro a y
        funext i
        change q (v a i * y i) = Ideal.Quotient.mk p a * q (y i)
        rw [map_mul,hc] }
  refine ⟨F,?_,fun y ↦ ?_⟩
  · intro z
    choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (z i)
    exact ⟨fun i ↦ v (a i) i,funext fun i ↦ (hc _ _).trans (ha i)⟩
  · constructor
    · intro h
      choose x hx using fun i ↦ (hk (y i)).mp (congrFun h i)
      refine ⟨x,funext fun i ↦ ?_⟩
      change v s i * x i = y i
      rw [hs,hx]
    · rintro ⟨x,rfl⟩
      funext i
      apply (hk _).mpr
      change t ∣ v s i * x i
      rw [hs]
      exact dvd_mul_right _ _

end BMSZ.Orbit.Eigenflag
