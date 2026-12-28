import CombUnipotent.Theory.SiegelFrobeniusDistribution

/-! # Automatic continuity into any normalized scalar section model -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {χ : UnitaryCharacter R.G} {P : Subgroup R.G} {α : P →* ℂ}

variable {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ψ : u.frame.native.large →* ℂ} {L : Sections R} (B : ScalarSection u ψ L)
  (T : Distribution d χ (u.frame.native.char ψ))

theorem section_vector (v : Model n) : ∃ x, B.compact x = T.values v :=
  (B.full _).mpr ⟨compact d χ v T.eval,fun t a ↦ T.transform v a t⟩

theorem extends_to_sections :
    ∃ f : Model n →L[ℂ] L.X, ∀ v, B.compact (f v) = T.values v := by
  choose f hf using section_vector B T
  let m : Model n →ₗ[ℂ] L.X :=
    { toFun := f
      map_add' := fun v w ↦ B.inj (by rw [hf,map_add,map_add,hf,hf])
      map_smul' := fun c v ↦ B.inj (by rw [hf,map_smul,map_smul,hf]; rfl) }
  have : BaireSpace (Model n) := frechet_baire _
  have hm : Continuous m := by
    apply continuous_of_graph m
    intro x y z hx hy
    apply B.inj
    apply ContinuousMap.ext
    intro a
    let ev := (ContinuousMap.evalCLM ℂ (M := ℂ) a).comp B.compact
    have hv := (ev.continuous.tendsto y).comp hy
    have hw := ((T.eval.comp (twisted d χ a.val)).continuous.tendsto x).comp hx
    rw [show B.compact (m x) = T.values x from hf x]
    exact tendsto_nhds_unique hw (hv.congr' (Filter.Eventually.of_forall
      fun j ↦ DFunLike.congr_fun (hf (z j)) a))
  exact ⟨⟨m,hm⟩,hf⟩

end BMSZ.Theory.SiegelFrobenius
