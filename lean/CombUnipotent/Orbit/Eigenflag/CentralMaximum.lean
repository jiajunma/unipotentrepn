import CombUnipotent.Orbit.Eigenflag.CentralAttainment

/-! # Power-rank maxima on the central fibre at arbitrary insertion depth -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}

variable {y : C.g × ℂ}

/-- A simultaneous power-rank maximum on the actual geometric
central fibre, computed in the translated matrix coordinates. -/
def central_maximum (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (T : Module.End ℂ V)
    (xs : DualPart) (k : ℕ) (A : C.g) : Prop :=
  in_hull b (punctured_image C T xs k) (A,0) ∧
    ∀ B : C.g, in_hull b (punctured_image C T xs k) (B,0) →
      ∀ i, powerRank (T + B.val) i ≤ powerRank (T + A.val) i

theorem central_upper [Finite τ] (ht : T ∈ C.g) (hp : Partition o xs)
    (he : C.ε = if o then 1 else -1) (hd : finrank ℂ V = xs.sum + 2*k)
    {A : C.g} (ha : in_hull b (punctured_image C T xs k) (A,0)) (i : ℕ) :
    powerRank (T + A.val) i ≤ ranks (glInduce o xs [k]) i := by
  obtain ⟨P,hP⟩ := (central_fibre ht A).mp ha
  exact hP.collapse_rank (C.g.add_mem ht A.prop) he hp hd i

theorem central_maximum_iff [Finite τ] (ht : T ∈ C.g) (hp : Partition o xs)
    (he : C.ε = if o then 1 else -1) (hd : finrank ℂ V = xs.sum + 2*k)
    (A : C.g) : central_maximum b T xs k A ↔ HasColumns (T + A.val) (glInduce o xs [k]) := by
  constructor
  · rintro ⟨ha,hm⟩ i
    obtain ⟨B,hb,hc⟩ := central_maximum_exists (b := b) ht hp he hd
    exact le_antisymm (central_upper ht hp he hd ha i) ((hc i).symm.trans_le (hm B hb i))
  · intro hc
    exact ⟨(central_attainment ht hp hc).1,fun _ hb i ↦
      (central_upper ht hp he hd hb i).trans_eq (hc i).symm⟩

end BMSZ.Orbit.Eigenflag
