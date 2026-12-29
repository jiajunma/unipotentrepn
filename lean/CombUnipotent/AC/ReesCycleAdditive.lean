import CombUnipotent.AC.ReesCycleValue

/-! # Applying equivariant additivity to the exact submodule sequence
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Analysis.SectionTen.Moment Orbit

variable {S R Γ L : Type} [CommRing S] [Ring R] [AddCommGroup L] [PartialOrder L]
    (σ : S →+* R) (u : Γ → Rˣ) (C : Associated.{0} S Γ L)
    {X Y : ModuleCat.{0} R}

theorem cycle_short (h : validAt σ u C X) (U : Submodule R X) :
    validAt σ u C (ModuleCat.of R U) ∧ validAt σ u C (ModuleCat.of R (X ⧸ U)) ∧
      cycleValue σ u C X =
        cycleValue σ u C (ModuleCat.of R U) + cycleValue σ u C (ModuleCat.of R (X ⧸ U)) := by
  let := Module.compHom X σ
  let := Module.compHom U σ
  let := Module.compHom (X ⧸ U) σ
  let i : U →ₗ[S] X := forgetMap σ (X := ModuleCat.of R U) (Y := X) U.subtype
  let q : X →ₗ[S] X ⧸ U := forgetMap σ (X := X) (Y := ModuleCat.of R (X ⧸ U)) U.mkQ
  have he : i.range = q.ker := by
    ext x
    change (∃ a : U, U.subtype a = x) ↔ U.mkQ x = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y,e⟩ ↦ e ▸ y.prop, fun hx ↦ ⟨⟨x,hx⟩,rfl⟩⟩
  exact C.short (v := move u (ModuleCat.of R U)) (w := move u X)
    (t := move u (ModuleCat.of R (X ⧸ U))) i q U.subtype_injective U.mkQ_surjective he
    (fun _ _ ↦ rfl) (fun g x ↦ map_smul U.mkQ (u g : R) x) h

variable [IsOrderedAddMonoid L] {D : ModuleCat.{0} R → Prop}

theorem cycle_additive (hd : ∀ X, D X → validAt σ u C X) :
    additive D (cycleReading σ u C) := by
  refine ⟨cycle_iso σ u C,?_⟩
  intro X hx U
  obtain ⟨hu,hq,h⟩ := cycle_short σ u C (hd X hx) U
  rwa [cycle_value σ u C (hd X hx),cycle_value σ u C hu,cycle_value σ u C hq]

theorem read_cycle (hd : ∀ X, D X → validAt σ u C X) (hx : D X) (hy : D Y)
    (h : sameClass.{0} D X Y) :
    cycleValue σ u C X = cycleValue σ u C Y := by
  have he := h L _ (cycle_additive σ u C hd)
  rwa [cycle_value σ u C (hd X hx),cycle_value σ u C (hd Y hy)] at he

end BMSZ.AC.Rees
