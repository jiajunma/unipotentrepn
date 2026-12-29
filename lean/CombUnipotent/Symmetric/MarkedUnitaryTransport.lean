import CombUnipotent.Symmetric.MarkedHermitianSigns
import CombUnipotent.Symmetric.MarkedUnitaryScale

/-! # Realizing each permutation that preserves the signed Hermitian pairing -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Orbit Frame
open scoped ComplexConjugate

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {X : UnitaryData V} {B C : Basis (Fin n) ℂ V} {x y : Marked n} {σ : S n}

namespace UnitaryFrame

theorem pair_ne (hb : x.UnitaryFrame X B) (i : Fin n) : X.form.B (B i) (B (x.partner i)) ≠ 0 :=
  (hb i _).mpr (x.twice i).symm

theorem pair_zero (hb : x.UnitaryFrame X B) {i j : Fin n} (he : j ≠ x.partner i) :
    X.form.B (B i) (B j) = 0 :=
  X.form.swap_zero (by by_contra hn; exact he ((hb _ _).mp hn))

theorem matching_scales (hb : x.UnitaryFrame X B) (hc : y.UnitaryFrame X C)
    (hp : σ • hb.signed = hc.signed) :
    ∃ t : Fin n → ℂˣ, ∀ i, (t i : ℂ) * conj (t (x.partner i) : ℂ) *
      X.form.B (C (σ i)) (C (σ (x.partner i))) = X.form.B (B i) (B (x.partner i)) := by
  obtain ⟨he, hs⟩ := (hb.signed_iff hc σ).mp hp
  have hn (i : Fin n) : X.form.B (C (σ i)) (C (σ (x.partner i))) ≠ 0 := by
    rw [← he]
    exact hc.pair_ne _
  let r (i : Fin n) := X.form.B (B i) (B (x.partner i)) /
    X.form.B (C (σ i)) (C (σ (x.partner i)))
  have hr (i : Fin n) : conj (r i) = r (x.partner i) := by
    unfold r
    rw [map_div₀, X.form.herm, X.form.herm, x.twice]
  have hf (i : Fin n) (hi : x.partner i = i) : 0 < (r i).re := by
    have hb' := hb.pair_ne i
    have hc' := hn i
    unfold r
    rw [hi] at hb' hc' ⊢
    exact ratio_pos X.form hb' hc' (hs i)
  obtain ⟨t, ht⟩ := unitary_scale x r (fun i ↦ div_ne_zero (hb.pair_ne i) (hn i)) hr hf
  exact ⟨t, fun i ↦ (eq_div_iff (hn i)).mp (ht i)⟩

end UnitaryFrame

theorem unitary_transport_iff (hb : x.UnitaryFrame X B) (hc : y.UnitaryFrame X C) (σ : S n) :
    (∃ g : X.group, Carries B C σ g.val) ↔ σ • hb.signed = hc.signed := by
  constructor
  · rintro ⟨g, hg⟩
    exact hb.signed_transport hc (g := g) hg
  · intro hp
    obtain ⟨t, ht⟩ := hb.matching_scales hc hp
    have he := ((hb.signed_iff hc σ).mp hp).1
    have hf : transport B C σ t ∈ X.group := by
      rw [unitary_basis_iff X B]
      intro i j
      rw [transport_apply, transport_apply, X.form.smul, X.form.smul_right, ← mul_assoc]
      by_cases hij : j = x.partner i
      · subst j
        exact ht i
      · have hn : σ j ≠ y.partner (σ i) := by rw [he]; exact σ.injective.ne hij
        rw [hb.pair_zero hij, hc.pair_zero hn, mul_zero]
    exact ⟨⟨_, hf⟩, carries_transport B C σ t⟩

end BMSZ.Counting.Symmetric.Marked
