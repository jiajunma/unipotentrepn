import CombUnipotent.Annihilator.Adjoint
import CombUnipotent.Annihilator.AdNilpotent
import CombUnipotent.Annihilator.StringStability
import CombUnipotent.Annihilator.RootStringStep
import CombUnipotent.Annihilator.HighestWeight

/-! # Local nilpotence of a root operator in a simple module
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

open StringOperator

variable {D : LieData} (M : Fibre D.U)

/-- Brackets in the chosen differentiated module. -/
theorem gen_commutator (x y : D.L) :
    M.d (D.gen ⁅x,y⁆) =
      M.d (D.gen x) * M.d (D.gen y) - M.d (D.gen y) * M.d (D.gen x) := by
  change M.d (D.gen (LieAlgebra.ad ℂ D.L x y)) = _
  rw [D.bracket_gen, map_sub, map_mul, map_mul]

theorem locally_nilpotent_stable (x : D.L) (ha : IsNilpotent (LieAlgebra.ad ℂ D.L x))
    (u : D.U) (v : M.V) (hv : v ∈ (M.d (D.gen x)).maxGenEigenspace 0) :
    M.d u v ∈ (M.d (D.gen x)).maxGenEigenspace 0 := by
  refine generated_stable M.d (Set.range D.gen) (enveloping_generated D.L) _ ?_ u v hv
  rintro _ ⟨y, rfl⟩
  obtain ⟨n, hn⟩ := ha
  exact ad_string_stable _ (LieAlgebra.ad ℂ D.L x) (fun z ↦ M.d (D.gen z))
    (by simp) (gen_commutator M x) (commutator_stable _) n y (by rw [hn]; rfl)

/-- A single nonzero locally nilpotent vector suffices, even for an
infinite-dimensional simple module. -/
theorem root_nilpotent (s : M.Simple) (h x : D.L) {c : ℂ} (hc : c ≠ 0)
    (he : ⁅h,x⁆ = c • x) {v : M.V} (hv : v ≠ 0)
    (hn : v ∈ (M.d (D.gen x)).maxGenEigenspace 0) (z : M.V) :
    z ∈ (M.d (D.gen x)).maxGenEigenspace 0 := by
  obtain ⟨k, _, hk⟩ := D.ad_nilpotent h x hc he
  rcases s.2 _ (locally_nilpotent_stable M x ⟨k, hk⟩) with hb | ht
  · rw [hb, Submodule.mem_bot] at hn
    exact (hv hn).elim
  · exact ht.ge Submodule.mem_top

end BMSZ.Counting.Continuation.AV
