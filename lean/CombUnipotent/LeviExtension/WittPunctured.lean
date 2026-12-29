import CombUnipotent.LeviExtension.WittPower
import CombUnipotent.LeviExtension.WittSeparation
import CombUnipotent.LeviExtension.WittTrace
import CombUnipotent.Analysis.IntegralPolarCover

/-! # The two punctured symbol coordinates on the given compact cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

open ClassicalSpace ClassicalSpace.PolarOrbit
variable {G : Type} [Group G] (s : Cover G Q)

/-- The symbol at a split scalar, with the source extended by zero. -/
def total (g : G) (c : ℂ) (y : End ℂ (middle Q E)) : End ℂ V :=
  (s.rep g).conj (c • grading hE + middleLift hE y)

theorem total_eq (g : G) (c : ℂ) (y : End ℂ (middle Q E)) :
    total hE s g c y = c • (s.rep g).conj (grading hE) + (s.rep g).conj (middleLift hE y) := by
  rw [total,map_add,map_smul]

theorem total_cartan (g : G) (c : ℂ) {y : End ℂ (middle Q E)}
    (hy : y ∈ hE.adapted.space.p) : total hE s g c y ∈ Q.p :=
  Q.conj_mem_p (s.compact g)
    (Q.p.add_mem (Q.p.smul_mem c (grading_cartan hE)) (middle_cartan hE y hy))

theorem total_grading (g : G) {c : ℂ} (hc : c ≠ 0)
    {m : ℕ} (hm : Even m) (hn : finrank ℂ V ≤ m+1)
    {y : End ℂ (middle Q E)} (hy : IsNilpotent y) :
    splitPower c m (total hE s g c y) = (s.rep g).conj (grading hE) := by
  have h := splitPower_eq (grading_cubic hE) (grading_mul_middle hE y)
    (middle_mul_grading hE y) hm (middle_power hE y hy hn) hc
  let f := (s.rep g).conjAlgEquiv ℂ
  change splitPower c m (f (c • grading hE + middleLift hE y)) = f (grading hE)
  rw [splitPower,← map_pow,← map_smul]
  exact congrArg f h

theorem total_middle (g : G) {c : ℂ} (hc : c ≠ 0)
    {m : ℕ} (hm : Even m) (hn : finrank ℂ V ≤ m+1)
    {y : End ℂ (middle Q E)} (hy : IsNilpotent y) :
    total hE s g c y - c • splitPower c m (total hE s g c y) =
      (s.rep g).conj (middleLift hE y) := by
  rw [total_grading hE s g hc hm hn hy,total_eq,add_sub_cancel_left]

theorem source_recovery (g : G) {c : ℂ} (hc : c ≠ 0)
    {m : ℕ} (hm : Even m) (hn : finrank ℂ V ≤ m+1)
    {y : End ℂ (middle Q E)} (hy : IsNilpotent y) :
    (s.rep g).symm.conj
      (total hE s g c y - c • splitPower c m (total hE s g c y)) = middleLift hE y := by
  rw [total_middle hE s g hc hm hn hy]
  apply LinearMap.ext
  intro x
  simp

end BMSZ.Theory.LeviExtension.CompactBase
