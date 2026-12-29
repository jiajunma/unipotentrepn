import CombUnipotent.Analytic.MatrixEvenSigns

/-! # Evenness and orbits after quotienting by the central signs -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_signed_quotient_even {n : ℕ} (N : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ) [N.Normal]
    (hN : N ≤ Subgroup.center (Matrix (Fin n) (Fin n) ℂ)ˣ) (hd : IsDiscrete (N : Set (Matrix (Fin n)
    (Fin n) ℂ)ˣ)) (hs : (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) ∈ N) {x e f : Matrix (Fin n) (Fin n) ℂ}
    (t : Triple x e f) :
    AnalyticallyEven (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal n) x ↔ EvenWeights x := by
  constructor
  · intro he
    exact analytic_even (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd)
      matrix_principal_generators he
  · intro he
    refine (quotient_even_iff (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd
      (matrixPrincipal n) t).mpr ?_
    unfold killsDefect neutralDefect
    refine N.mul_mem ?_ ?_
    · rcases (matrix_even_sign t).mp he with h1 | hm
      · rw [h1]
        exact N.one_mem
      · rw [hm]
        exact hs
    · refine N.inv_mem ?_
      rw [matrix_principal_unit]
      exact N.pow_mem hs _

theorem matrix_signed_quotient_orbit {n : ℕ} (N : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ) [N.Normal]
    (hN : N ≤ Subgroup.center (Matrix (Fin n) (Fin n) ℂ)ˣ) (hd : IsDiscrete (N : Set (Matrix (Fin n)
    (Fin n) ℂ)ˣ)) (hs : (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) ∈ N) (O : Set (Matrix (Fin n) (Fin n) ℂ)) :
    AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal n) O ↔ EvenOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) O := by
  constructor
  · intro ha
    exact quotient_orbit_even_source (unitData _) N hN hd (matrix_principal_generators (n := n)) ha
  · rintro ⟨x, e, f, hr, he⟩
    refine ⟨x, e, f, (quotient_represents (unitData _) N hN hd O x e f).mpr hr, ?_⟩
    let t := hr.1
    apply (quotient_even_iff (unitData _) N hN hd (matrixPrincipal n) t).mpr
    unfold killsDefect neutralDefect
    apply N.mul_mem
    · rcases (matrix_even_sign t).mp he with hx | hx
      · rw [hx]
        exact N.one_mem
      · rw [hx]
        exact hs
    · apply N.inv_mem
      rw [matrix_principal_unit]
      exact N.pow_mem hs _

end BMSZ.Counting.Analytic
