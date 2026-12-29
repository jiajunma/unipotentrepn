import CombUnipotent.Howe.FirstCommutants
import CombUnipotent.Howe.FirstGeneration
import CombUnipotent.Howe.NativeComparison
import CombUnipotent.Howe.NativeLowest

/-!
# Joint lowest spaces for the normalized real dual pair

Both compact actions use the same complement to the closed span of
lower full-group orbits. In each degree the two compact commutants
commute there. This gives both cyclicity statements on Schwartz space.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory.GoodIntegral.OscillatorChoice.Rallis.Ladder
open BMSZ.Howe Symplectic

attribute [local instance] dk_compact dk_count dk_left dk_finite dk_open dk_right Two.model_poly

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

theorem first_generation (d : ℕ) (J : Lowest (grade P.dim d) (P.earlier d).topologicalClosure)
    (js : InvariantUnder P.compactSource J.space)
    (jt : InvariantUnder P.compactTarget J.space) :
    js.Commuting jt ∧
      (∀ v : J.space, ∀ n, js.Generates v (grade P.dim n) (P.byTarget d v)) ∧
      (∀ v : J.space, ∀ n, jt.Generates v (grade P.dim n) (P.bySource d v)) := by
  obtain ⟨Y, a, b, c, e⟩ := P.grade_model
  have gs := S.space.postHowe_invariants A.space P.model.howe
  have gt := S.space.preHowe_invariants A.space P.model.howe
  have hi : ∀ n < d, grade P.dim n ≤ (P.earlier d).topologicalClosure :=
    fun _ hn ↦ (P.grade_earlier hn).trans (P.earlier d).le_topologicalClosure
  have fd (n) : FiniteDimensional ℂ (grade P.dim n) := by infer_instance
  have := Submodule.finiteDimensional_of_le J.inside
  have hs := J.first A.dk P.sourceStrong js fd a c gs
    (P.earlier d).isClosed_topologicalClosure (P.target_earlier d).closure hi
  have ht := J.first S.dk P.targetStrong jt fd b e gt
    (P.earlier d).isClosed_topologicalClosure (P.source_earlier d).closure hi
  have hc := J.commuting (P.target_discard d) (P.source_discard d) ht hs b a gt gs
    (fun _ _ h u ↦ S.space.phases_commute A.space P.model.howe h u)
  refine ⟨hc.symm, fun v ↦ ?_, fun v ↦ ?_⟩
  · refine J.generate (P.source_discard d) hs a c gs v
      (Submodule.isClosed_topologicalClosure _) ((P.target_earlier d).adjoin_orbit v)
      (Submodule.topologicalClosure_mono le_sup_left) ?_
    intro T he hm
    exact P.target_orbit d v (compact_cyclic S.dk P.targetStrong js jt hc.symm v T he hm)
  refine J.generate (P.target_discard d) ht b e gt v
    (Submodule.isClosed_topologicalClosure _) ((P.source_earlier d).adjoin_orbit v)
    (Submodule.topologicalClosure_mono le_sup_left) ?_
  intro T he hm
  exact P.source_orbit d v (compact_cyclic A.dk P.sourceStrong jt js hc v T he hm)

theorem harmonics : Nonempty P.Harmonics := by
  choose J js jt using P.lowest
  refine ⟨fun d ↦ (J d).space, fun d ↦ (J d).inside, js, jt, ?_,
    fun d ↦ (P.first_generation d (J d) (js d) (jt d)).2.1,
    fun d ↦ (P.first_generation d (J d) (js d) (jt d)).2.2⟩
  intro d
  exact (J d).covers.trans (sup_le (Submodule.topologicalClosure_mono le_sup_left)
    (le_trans le_sup_right (Submodule.le_topologicalClosure _)))

theorem compact_layers : Nonempty P.CompactLayers := by
  obtain ⟨H⟩ := P.harmonics
  exact ⟨H.layers⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
