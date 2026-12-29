import CombUnipotent.Symmetric.MarkedScalarLieForms
import CombUnipotent.Symmetric.MarkedScalarLieOperators

/-! # Reconstructing a linear operator from separate scalar derivatives -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : SmoothGroup} {D : LieData} {U : Type} [AddCommGroup U] [Module ℂ U]
  (p : LieData.RealMap A D) (hp : Function.Surjective p.map)
  (ρ : Representation ℂ A.G U)

/-- The choice of a complex functional for each pair may be arbitrary. -/
def ScalarDifferentials : Prop :=
  ∀ v (L : Dual ℂ U), ∃ P : Dual ℂ D.L, ∀ X,
    A.Differential X (fun g ↦ L (ρ g v)) (P (p.map X))

variable (P : U → Dual ℂ U → Dual ℂ D.L)
  (hP : ∀ v (L : Dual ℂ U) X, A.Differential X
    (fun g ↦ L (ρ g v)) (P v L (p.map X)))

include hp hP in
theorem scalar_dual_add (v : U) (L K : Dual ℂ U) (Z : D.L) :
    P v (L + K) Z = P v L Z + P v K Z := by
  obtain ⟨X, rfl⟩ := hp Z
  exact complex_differential_unique (hP v (L + K) X)
    (coefficient_dual_add ρ X v L K (hP v L X) (hP v K X))

include hp hP in
theorem scalar_dual_scale (v : U) (c : ℂ) (L : Dual ℂ U) (Z : D.L) :
    P v (c • L) Z = c * P v L Z := by
  obtain ⟨X, rfl⟩ := hp Z
  exact complex_differential_unique (hP v (c • L) X)
    (coefficient_dual_scale ρ X v L c (hP v L X))

include hp hP in
theorem scalar_vector_add (u v : U) (L : Dual ℂ U) (Z : D.L) :
    P (u + v) L Z = P u L Z + P v L Z := by
  obtain ⟨X, rfl⟩ := hp Z
  exact complex_differential_unique (hP (u + v) L X)
    (coefficient_vector_add ρ X u v L (hP u L X) (hP v L X))

include hp hP in
theorem scalar_vector_scale (v : U) (c : ℂ) (L : Dual ℂ U) (Z : D.L) :
    P (c • v) L Z = c * P v L Z := by
  obtain ⟨X, rfl⟩ := hp Z
  exact complex_differential_unique (hP (c • v) L X)
    (coefficient_vector_scale ρ X v L c (hP v L X))

variable [FiniteDimensional ℂ U]

include hp hP in
theorem coefficient_operator (Z : D.L) :
    ∃ T : End ℂ U, ∀ v (L : Dual ℂ U), L (T v) = P v L Z := by
  have h (v : U) : ∃ w : U, ∀ L : Dual ℂ U, L w = P v L Z :=
    complex_dual_representable (fun L ↦ P v L Z)
      (fun L K ↦ scalar_dual_add p hp ρ P hP v L K Z)
      (fun c L ↦ scalar_dual_scale p hp ρ P hP v c L Z)
  choose t ht using h
  have ha (u v : U) : t (u + v) = t u + t v := by
    apply vector_dual_eq
    intro L
    rw [map_add, ht, ht, ht, scalar_vector_add p hp ρ P hP]
  have hs (c : ℂ) (v : U) : t (c • v) = c • t v := by
    apply vector_dual_eq
    intro L
    rw [map_smul, smul_eq_mul, ht, ht, scalar_vector_scale p hp ρ P hP]
  exact ⟨{ toFun := t, map_add' := ha, map_smul' := hs }, ht⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
