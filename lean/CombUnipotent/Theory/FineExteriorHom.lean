import CombUnipotent.Theory.Continuous

/-! # Multiplicities in a finite family of compact types -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

variable {G K : Type} [Group G] [Group K]

/-- Continuous intertwiners into the restriction along the compact
group homomorphism. -/
def Hom (i : K →* G) (T : Action K) (X : Action G) :
    Submodule ℂ (T.V →L[ℂ] X.V) where
  carrier := {f | ∀ k v, f (T.act k v) = X.act (i k) (f v)}
  zero_mem' := by intro k v; simp
  add_mem' := by
    intro f g hf hg k v
    change f (T.act k v) + g (T.act k v) = X.act (i k) (f v + g v)
    rw [hf,hg,map_add]
  smul_mem' := by
    intro c f hf k v
    change c • f (T.act k v) = X.act (i k) (c • f v)
    rw [hf,map_smul]

theorem mem {i : K →* G} {T : Action K} {X : Action G} {f : T.V →L[ℂ] X.V} :
    f ∈ Hom i T X ↔ ∀ k v, f (T.act k v) = X.act (i k) (f v) := Iff.rfl

/-- Total multiplicity of the selected types. Applications also
verify finite dimensionality of the individual Hom spaces. -/
def mass {J : Type} [Fintype J] (i : K →* G) (T : J → Action K) (X : Action G) : ℕ :=
  ∑ j, Module.finrank ℂ (Hom i (T j) X)

end BMSZ.Theory.FineExterior
