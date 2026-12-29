import CombUnipotent.Symmetric.MarkedTopFamilyEquiv

/-! # Automatic continuity and regularity in ordinary and lifted coordinates -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Theory FiniteIrrep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
  {A A' : Set (Action G)} (h : ClassConditions A)
  {n : ℕ} {x : Marked n} {u : Bool} {V : Type} [AddCommGroup V] [Module ℂ V]
  (B : Basis (Fin n) ℂ V) (e : x.motions u → G)
  (T : (Fin n → ℤ) → G →* ℂ) (d : (Fin n → ℤ) → Dual ℂ (diagonalLie B))
  (z : G) (c : ℂ)

variable (w : (Fin n → ℤ) → Fin n → ℤ)

/-- A group coordinate map with continuous inverse suffices. The weight
test is required only as a consequence of the differential. -/
theorem differential_regular {H : Type} [Group H] [TopologicalSpace H]
    (p : H →* x.torus u) (f : H ≃* G) (hi : Continuous f.symm)
    (hd : ∀ ν χ, HasCartanDifferential B e χ (d ν) →
      RegularWeight p (χ.comp f.toMonoidHom) (w ν)) :
    ∀ ν χ, HasCartanDifferential B e χ (d ν) →
      RegularWeight (p.comp f.symm.toMonoidHom) χ (w ν) := by
  intro ν χ hχ
  have hr := (hd ν χ hχ).comp f.symm.toMonoidHom hi
  have ha : (χ.comp f.toMonoidHom).comp f.symm.toMonoidHom = χ := by
    apply MonoidHom.ext
    intro g
    change χ (f (f.symm g)) = χ g
    rw [f.apply_symm_apply]
  rwa [ha] at hr

section Ordinary

variable (f : x.torus u ≃* G) (hi : Continuous f.symm)
  (hd : ∀ ν χ, HasCartanDifferential B e χ (d ν) →
    HasWeight (χ.comp f.toMonoidHom) (w ν))

include hi hd in
theorem automatic_of_ordinary : AutomaticContinuity B e d :=
  fun ν χ hχ ↦ (differential_regular B e d w (.id _) f hi
      (fun μ ψ hψ ↦ (hd μ ψ hψ).regular) ν χ hχ).1

include hi hd in
theorem classFamily_regular (Γ : (Fin n → ℤ) → IrrepClasses G)
    (hΓ : ClassFamily B e T d z c Γ) (ν : Fin n → ℤ) :
    RegularWeight f.symm.toMonoidHom (FiniteIrrep.characterEquiv G (Γ ν)) (w ν) := by
  have hν := ((classFamily_iff B e T d z c Γ).mp hΓ).2.1 ν
  exact differential_regular B e d w (.id _) f hi
      (fun μ ψ hψ ↦ (hd μ ψ hψ).regular) ν _ hν

end Ordinary

section Lifted

variable (e' : x.motions true → G) (f : x.detCover ≃* G) (hi : Continuous f.symm)
  (hd : ∀ ν χ, HasCartanDifferential B e' χ (d ν) →
    Det.HasLiftWeight (χ.comp f.toMonoidHom) (w ν))

include hi hd in
theorem automatic_of_lifted : AutomaticContinuity B e' d :=
  fun ν χ hχ ↦ (differential_regular B e' d w (Det.project x) f hi
      (fun μ ψ hψ ↦ (hd μ ψ hψ).regular) ν χ hχ).1

include hi hd in
theorem lifted_classFamily_regular (Γ : (Fin n → ℤ) → IrrepClasses G)
    (hΓ : ClassFamily B e' T d z c Γ) (ν : Fin n → ℤ) :
    RegularWeight ((Det.project x).comp f.symm.toMonoidHom)
      (FiniteIrrep.characterEquiv G (Γ ν)) (w ν) := by
  have hν := ((classFamily_iff B e' T d z c Γ).mp hΓ).2.1 ν
  exact differential_regular B e' d w (Det.project x) f hi
      (fun μ ψ hψ ↦ (hd μ ψ hψ).regular) ν _ hν

end Lifted

end BMSZ.Counting.Symmetric.Marked.Cartan
