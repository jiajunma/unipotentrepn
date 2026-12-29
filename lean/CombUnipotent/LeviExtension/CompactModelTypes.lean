import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.FineExteriorHom

/-! # Intertwiners for the compact isotropy group of the flag -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
  {S : Sections D X Y}

open FineExterior

/-- Compact Levi intertwiners without a choice of splitting of the
finite cover. Two representatives of the same element give the same
transformation rule whenever the central kernel acts trivially. -/
def compactWeights (S : Sections D X Y) (T : Action K) :
    Submodule ℂ (T.V →L[ℂ] X.V) where
  carrier := {p | ∀ (q : Q) (k : K), (q : G) = k → ∀ v,
    p (T.act k v) = X.act (S.levi q) (p v)}
  zero_mem' := by intro q k e v; simp
  add_mem' := by
    intro f g hf hg q k e v
    change f (T.act k v) + g (T.act k v) = X.act (S.levi q) (f v + g v)
    rw [hf q k e,hg q k e,map_add]
  smul_mem' := by
    intro c f hf q k e v
    change c • f (T.act k v) = X.act (S.levi q) (c • f v)
    rw [hf q k e,map_smul]

variable {T : Action K}

theorem compactWeights_apply (p : compactWeights S T) (q : Q) (k : K)
    (e : (q : G) = k) (v : T.V) :
    p.val (T.act k v) = X.act (S.levi q) (p.val v) :=
  p.prop q k e v

theorem compactWeights_coefficient (p : compactWeights S T) (v : T.V) :
    CompactLaw S (fun k ↦ p.val (T.act k v)) := by
  intro q k e l
  dsimp only
  rw [map_mul]
  exact compactWeights_apply p q k e (T.act l v)

/-- Restriction to any given subgroup of the compact Levi.
Admissibility already follows from the smaller factor. -/
theorem compactWeights_finite {L : Type} [Group L] (T : Action K)
    (i : L →* K) (j : L →* H) (p : L → Q)
    (hp : ∀ a, (p a : G) = i a)
    (he : ∀ a, X.act (S.levi (p a)) = X.act (j a))
    (R : Action L) (r : T.V ≃L[ℂ] R.V)
    (hr : ∀ k v, r (T.act (i k) v) = R.act k (r v))
    (h : FiniteDimensional ℂ (Hom j R X)) :
    FiniteDimensional ℂ (compactWeights S T) := by
  let φ : compactWeights S T →ₗ[ℂ] Hom j R X :=
    { toFun f := ⟨f.val.comp r.symm.toContinuousLinearMap,by
        intro k v
        change f.val (r.symm (R.act k v)) = X.act (j k) (f.val (r.symm v))
        have a := hr k (r.symm v)
        rw [r.apply_symm_apply] at a
        rw [← a,r.symm_apply_apply,compactWeights_apply f _ _ (hp k),he]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  apply FiniteDimensional.of_injective φ
  intro f g e
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  have e' : f.val (r.symm (r v)) = g.val (r.symm (r v)) :=
    congrArg (fun t : Hom j R X ↦ t.val (r v)) e
  simpa using e'

end BMSZ.Theory.LeviExtension
