import CombUnipotent.Symmetric.MarkedLengthConclusion
import CombUnipotent.Symmetric.MarkedLineDiagonal
import CombUnipotent.Symmetric.MarkedTopAdmissible
import CombUnipotent.Symmetric.MarkedHaarInclusion

/-! # Continuous lines and the finite-length inclusion -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Theory.InducedUnitary BMSZ.Analysis BMSZ.Analysis.QuotientDual
open BMSZ.Analysis.SectionTen BMSZ.Counting.Symmetric.Marked BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked.Cartan

theorem admissible_of_length {G : Type} [Group G] [TopologicalSpace G] {K : Type} [Group K]
    [TopologicalSpace K] (i : K →* G) {V I : Type} [AddCommGroup V] [Module ℂ V] [Finite I]
    (X : Action G) (hx : StrongFrechet X) (P : Moment.Paths V G I)
    (D : Moment.Differential P (operators X))
    (hl : HarishChandra.FiniteLength (π := operators X) i D) :
    X ∈ admissibleActions i := by
  letI := hx.polynorm
  letI := hx.first
  exact ⟨hx, hl.countable.irreducible hx.complete⟩

theorem ordinary_chart_paths {G : Type} [Group G] [TopologicalSpace G] {V I : Type}
    [AddCommGroup V] [Module ℂ V] {n : ℕ} {x : Marked n} {u : Bool} (e : x.torus u ≃* G)
    (he : Continuous e) (v : I → x.motions u) (c : Moment.Coordinate V → I → ℂ) :
    OneParameterPaths (alongRays (fun y : x.motions u ↦ e (ray y)) v c) := by
  refine alongRays_paths (fun y : x.motions u ↦ e (ray y)) ?_ ?_ ?_ v c
  · change e (ray (0 : x.motions u)) = 1
    rw [ray_zero, map_one]
  · intro p q
    change e (ray (p + q)) = e (ray p) * e (ray q)
    rw [ray_add, map_mul]
  · intro p
    exact he.comp (ray_path p)

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
