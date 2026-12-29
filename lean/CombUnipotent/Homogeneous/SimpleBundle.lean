import CombUnipotent.Homogeneous.Subbundle

/-! # All invariant subspaces give subbundles and detect irreducibility -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

namespace Bundle
variable {E F H J : Bundle U r C}

variable (q : OrbitFamily U r C)

include q in
theorem realize_subspace (F : Bundle U r C) (P : Submodule ℂ F.space)
    (hp : InvariantFibre F.action.isotropy P) :
    ∃ (E : Bundle U r C) (f : E.Hom F), f.Injective ∧ range (f.app E.basepoint) = P := by
  have hr : Stabilizer.Polynomial U r F.action.isotropy := (F.fibre q).regular
  obtain ⟨m,τ,j,hτ,hi,hj,he⟩ := invariant_restriction hr hp
  let A : Stabilizer.Entry U r := ⟨F.base,m,τ,hτ⟩
  let E := associatedBundle q A
  have hc (u : G) (ha : u ∈ U E.base) (hb : u ∈ U F.base) (v : E.space) :
      j ((E.pullback q).act ⟨u,ha⟩ v) = (F.pullback q).act ⟨u,hb⟩ (j v) := by
    have hu : (E.pullback q).act ⟨u,ha⟩ v = τ ⟨u,hb⟩ v :=
      LinearMap.congr_fun (induced_origin τ ⟨u,hb⟩) v
    exact (congrArg j hu).trans (he ⟨u,hb⟩ v)
  let φ : Datum.Intertwiner (E.pullback q) (F.pullback q) := ⟨rfl,j,hc⟩
  have hφ : (extend φ).app E.basepoint = j := extend_origin φ
  exact ⟨E,extend φ,(Hom.injective_iff _).mpr (by rw [hφ]; exact hi),by rw [hφ]; exact hj⟩

include q in
theorem simple_iff (F : Bundle U r C) : F.Simple ↔ SimpleFibre F.action.isotropy := by
  constructor
  · rintro ⟨hne,hs⟩
    refine ⟨hne,fun P hp ↦ ?_⟩
    obtain ⟨E,f,hi,rfl⟩ := realize_subspace q F P hp
    rcases hs E f hi with h|h
    · exact Or.inl (LinearMap.range_eq_bot.mpr (h _))
    exact Or.inr (LinearMap.range_eq_top.mpr (h _))
  rintro ⟨hne,hs⟩
  refine ⟨hne,fun E f _ ↦ ?_⟩
  rcases hs _ f.invariant_range with h|h
  · exact Or.inl (f.zero_iff.mpr (LinearMap.range_eq_bot.mp h))
  exact Or.inr (f.surjective_iff.mpr (LinearMap.range_eq_top.mp h))

end Bundle

end BMSZ.Homogeneous
