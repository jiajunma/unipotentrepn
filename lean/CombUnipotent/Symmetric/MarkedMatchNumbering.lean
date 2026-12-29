import CombUnipotent.Symmetric.MarkedMatchMarking
import CombUnipotent.Symmetric.MarkedUnitaryFamilies

/-! # Testing conjugacy of the numbered ordinary and genuine families of Counting (4.3) -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Matches

variable {n : ℕ} {x y : Marked n} {σ a b : S n} {C D : Fin n → Fin n → Prop}
  {w : Fin n → ℤ} (hp : x.Matches y σ) (ho : b * σ = a)

/-- The common translate may be chosen arbitrarily. -/
theorem linear_at (hc : x.SameCompact false a σ C D)
    (γ : x.Ordinary false (x.baseWeight false C w a))
    (δ : y.Ordinary false (y.baseWeight false D w b)) (β : Fin n → ℤ)
    (e : b * σ = a) :
    (∀ ν z, γ.atWeight (arrange a ν) z = δ.atWeight (arrange b ν) (hp.relabel false z)) ↔
      σ • γ.marking (arrange a β) = δ.marking (arrange b β) := by
  subst a
  simp only [arrange_mul]
  rw [← hp.marking_iff (hp.baseWeight rfl hc w) γ δ (arrange b β)]
  constructor
  · intro h ν z
    obtain ⟨μ, rfl⟩ := (arrange b).surjective ν
    exact h μ z
  · exact fun h ν ↦ h (arrange b ν)

include ho

theorem linear_iff (hc : x.SameCompact false a σ C D)
    (γ : x.Ordinary false (x.baseWeight false C w a))
    (δ : y.Ordinary false (y.baseWeight false D w b)) :
    (∀ ν z, γ.atWeight (arrange a ν) z = δ.atWeight (arrange b ν) (hp.relabel false z)) ↔
      σ • γ.marking (arrange a (centralIndex w)) = δ.marking (arrange b (centralIndex w)) :=
  hp.linear_at hc γ δ (centralIndex w) ho

theorem unitary (hc : x.SameCompact true a σ C D)
    (γ : x.Ordinary true (x.baseWeight true C w a))
    (δ : y.Ordinary true (y.baseWeight true D w b)) (ν : Fin n → ℤ) (z : x.torus true) :
    γ.atWeight (arrange a ν) z = δ.atWeight (arrange b ν) (hp.relabel true z) := by
  subst a
  have h := hp.baseWeight rfl hc w
  have e : γ = hp.ordinary h true δ := (x.ordinary_subsingleton _).elim _ _
  rw [e, arrange_mul, hp.ordinary_apply]

theorem covered (hc : x.SameCompact true a σ C D)
    (γ : x.Genuine (x.baseWeight true C w a))
    (δ : y.Genuine (y.baseWeight true D w b)) (ν : Fin n → ℤ) (z : x.detCover) :
    γ.atWeight (arrange a ν) z = δ.atWeight (arrange b ν) (hp.relabelCover z) := by
  subst a
  have h := hp.baseWeight rfl hc w
  have e : γ = hp.genuine h δ := (x.genuineEquiv _).injective
    ((x.ordinary_subsingleton _).elim _ _)
  rw [e, arrange_mul, hp.genuine_apply]

end BMSZ.Counting.Symmetric.Marked.Matches
