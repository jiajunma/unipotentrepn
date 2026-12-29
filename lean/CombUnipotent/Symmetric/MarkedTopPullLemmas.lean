import CombUnipotent.Symmetric.MarkedTopFamilyRead

/-! # Bicontinuous intertwiners across groups and their scalar characters -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Theory BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.FiniteIrrep

theorem simple_space_isomorphic {G H : Type} [Group G] [Group H] [IsMulCommutative G]
    [IsMulCommutative H]
    (X : Action G) (Y : Action H) [FiniteDimensional ℂ X.V] [FiniteDimensional ℂ Y.V]
    (hx : X.Simple) (hy : Y.Simple) :
    Nonempty (X.V ≃L[ℂ] Y.V) := by
  let u : X.V ≃ₗ[ℂ] Y.V := (ofSimple X hx).frame.symm.trans (ofSimple Y hy).frame
  exact ⟨u.toContinuousLinearEquiv⟩

theorem transport_detects_scalar {G H : Type} [Group G] [Group H] (e : G ≃* H) (X : Action G)
    (Y : Action H)
    (χ : G →* ℂ) (ψ : H →* ℂ)
    (hx : ∀ g v, X.act g v = χ g • v) (hy : ∀ k v, Y.act k v = ψ k • v)
    (f : X.V ≃L[ℂ] Y.V)
    (hs : X.Simple) (hf : ∀ g v, f (X.act g v) = Y.act (e g) (f v)) :
    χ = ψ.comp e.toMonoidHom := by
  letI : Nontrivial X.V := hs.1
  obtain ⟨v, hv⟩ := exists_ne (0 : X.V)
  have hfv : f v ≠ 0 := by
    intro h
    apply hv
    apply f.injective
    rw [map_zero]
    exact h
  apply MonoidHom.ext
  intro g
  change χ g = ψ (e g)
  apply smul_left_injective ℂ hfv
  have h := hf g v
  rw [hx, map_smul, hy] at h
  exact h

theorem top_representative {G : Type} [Group G] {A : Set (Action G)} (P : simpleClasses A) :
    topClass P.out = P := by
  exact Quotient.out_eq P

theorem top_character_injective {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A : Set (Action G)} (h : ClassConditions A) (P Q : simpleClasses A)

    (he : FiniteIrrep.characterEquiv G (continuousClassEquiv h P).val = FiniteIrrep.characterEquiv G (continuousClassEquiv h Q).val) :
    P = Q := by
  apply underlying_injective h P Q
  exact (FiniteIrrep.characterEquiv G).injective he

theorem top_read_line {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A : Set (Action G)} (h : ClassConditions A) (χ : G →* ℂ) (hc : Continuous χ) :
    FiniteIrrep.characterEquiv G (continuousClassEquiv h (topClass (A := A)
      ⟨lineAction χ, h.lines χ hc, lineAction_simple χ⟩)).val = χ := by
  change (ofSimple (lineAction χ) (lineAction_simple χ)).character = χ
  exact FiniteIrrep.character_line χ

theorem top_continuous_comp {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H]
    (e : G ≃* H) (he : Continuous e) (ψ : H →* ℂ) (hc : Continuous ψ) :
    Continuous (ψ.comp e.toMonoidHom) := by
  exact hc.comp he

theorem top_pull_cancel {G H : Type} [Group G] [Group H] (e : G ≃* H) (χ : G →* ℂ) :
    (χ.comp e.symm.toMonoidHom).comp e.toMonoidHom = χ := by
  apply MonoidHom.ext
  intro g
  exact congrArg χ (e.symm_apply_apply g)

theorem top_pull_compose {G H K : Type} [Group G] [Group H] [Group K] (e : G ≃* H) (f : H ≃* K)
    (χ : K →* ℂ) :
    (χ.comp f.toMonoidHom).comp e.toMonoidHom = χ.comp (e.trans f).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  rfl

end BMSZ.Counting.Symmetric.Marked.Cartan
