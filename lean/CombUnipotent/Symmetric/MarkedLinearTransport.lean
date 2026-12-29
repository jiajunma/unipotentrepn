import CombUnipotent.Symmetric.MarkedLinearFrame
import CombUnipotent.Symmetric.MarkedTransport
import CombUnipotent.Symmetric.MarkedLinearScale

/-! # Realizing permutations of the eigenlines of real and quaternionic frames -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Frame Standard Orbit
open scoped ComplexConjugate

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {q : Bool}
  {X : LinearData q V} {B C : Basis (Fin n) ℂ V} {x y : Marked n} {σ : S n}

theorem LinearFrame.coefficient_square (a : Fin n → ℂˣ)
    (ha : ∀ i, X.J (B i) = (a i : ℂ) • B (x.partner i)) (i : Fin n) :
    conj (a i : ℂ) * (a (x.partner i) : ℂ) = jsign q := by
  have he := X.square (B i)
  rw [ha, map_smulₛₗ, ha, smul_smul, x.twice i] at he
  exact smul_left_injective ℂ (B.ne_zero i) he

theorem LinearFrame.intertwine (hb : x.LinearFrame X B) (hc : y.LinearFrame X C)
    {g : X.group} (hg : Carries B C σ g.val) (i : Fin n) :
    y.partner (σ i) = σ (x.partner i) := by
  obtain ⟨a, ha⟩ := hb i
  obtain ⟨b, hk⟩ := hc (σ i)
  obtain ⟨t, ht⟩ := hg i
  obtain ⟨s, hs⟩ := hg (x.partner i)
  have he : X.J (g.val (B i)) = g.val (X.J (B i)) := g.property _
  rw [ht, map_smulₛₗ, hk, ha, map_smul, hs, smul_smul, smul_smul] at he
  exact label_eq C (mul_ne_zero (by simpa using t.ne_zero) b.ne_zero) he

theorem linear_transport_iff (hb : x.LinearFrame X B) (hc : y.LinearFrame X C) (σ : S n) :
    (∃ g : X.group, Carries B C σ g.val) ↔ ∀ i, y.partner (σ i) = σ (x.partner i) := by
  constructor
  · rintro ⟨g, hg⟩
    exact hb.intertwine hc (g := g) hg
  · intro hp
    choose a ha using hb
    choose b hk using hc
    have he (i : Fin n) : conj (b (σ i) : ℂ) * (b (σ (x.partner i)) : ℂ) =
        conj (a i : ℂ) * (a (x.partner i) : ℂ) := by
      rw [← hp i, LinearFrame.coefficient_square b hk, LinearFrame.coefficient_square a ha]
    obtain ⟨t, ht⟩ := semilinear_scale x a (b ∘ σ) he
    let f := transport B C σ t
    have hf : X.J.comp f.toLinearMap = f.toLinearMap.comp X.J := by
      apply B.ext
      intro i
      change X.J (transport B C σ t (B i)) = transport B C σ t (X.J (B i))
      rw [transport_apply, map_smulₛₗ, hk, hp, ha, map_smul, transport_apply, smul_smul, smul_smul]
      exact congrArg (fun c : ℂ ↦ c • C (σ (x.partner i))) (ht i)
    exact ⟨⟨f, fun v ↦ DFunLike.congr_fun hf v⟩, carries_transport B C σ t⟩

end BMSZ.Counting.Symmetric.Marked
