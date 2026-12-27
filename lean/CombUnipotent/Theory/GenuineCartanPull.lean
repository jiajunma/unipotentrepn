import CombUnipotent.Theory.GenuineCartanCover

/-! # The lift of the signed pullback fixing the half determinant -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

variable {n : ℕ} {x y : Param (Fin n)} {g : SignedPerm (Fin n)}

/-- This formula will be compared with conjugation in the compact
normalizer. The equation defining the cover alone permits other lifts. -/
def change (g : SignedPerm (Fin n)) : group n →* group n :=
  (((pull g).prodMap (MonoidHom.id ℂˣ)).comp (group n).subtype).codRestrict (group n)
    (fun t ↦ (mem (pull g (torus n t)) t.val.2).mpr ((square t).trans (invariant g _).symm))

theorem coordinates (g : SignedPerm (Fin n)) (t : group n) :
    torus n (change g t) = pull g (torus n t) := rfl

theorem phase_change (g : SignedPerm (Fin n)) (t : group n) :
    phase n (change g t) = phase n t := rfl

theorem change_one (t : group n) : change 1 t = t :=
  ext (SplitVogan.pull_one _) rfl

theorem change_mul (g h : SignedPerm (Fin n)) (t : group n) :
    change (g*h) t = change h (change g t) :=
  ext (SplitVogan.pull_mul g h _) rfl

theorem continuous_change (g : SignedPerm (Fin n)) : Continuous (change g) := by
  apply continuous_induced_rng.mpr
  exact ((SplitVogan.pull_continuous g).comp (continuous_fst.comp continuous_subtypeVal)).prodMk
    (continuous_snd.comp continuous_subtypeVal)

def twist (χ : Character n) : group n →* ℂ := phase n * χ.comp (torus n)

theorem genuine (χ : Character n) : twist χ (deck n) = -1 := by
  change (-1 : ℂ) * χ 1 = _
  rw [map_one,mul_one]

theorem continuous_twist {χ : Character n} (hc : Continuous χ) : Continuous (twist χ) :=
  (Units.continuous_val.comp (continuous_snd.comp continuous_subtypeVal)).mul
    (hc.comp (continuous_fst.comp continuous_subtypeVal))

theorem compare {χ ψ : Character n} :
    twist ψ = (twist χ).comp (change g) ↔ ψ = χ.comp (pull g) := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro a
    obtain ⟨t,rfl⟩ := onto _ a
    have ht := DFunLike.congr_fun h t
    change phase n t * ψ (torus n t) = phase n t * χ (pull g (torus n t)) at ht
    exact mul_left_cancel₀ t.val.2.ne_zero ht
  rintro rfl
  rfl

theorem carries_iff :
    Carries g x y ↔ twist (SplitVogan.character y) =
      (twist (SplitVogan.character x)).comp (change g) :=
  SplitVogan.carries_iff_pull.trans compare.symm

theorem conjugate_iff (χ ψ : Character n) :
    (SplitVogan.relation .M n).r χ ψ ↔
      ∃ g : SignedPerm (Fin n), twist ψ = (twist χ).comp (change g) := by
  constructor
  · rintro ⟨g,_,he⟩
    exact ⟨g,compare.mpr he⟩
  rintro ⟨g,he⟩
  exact ⟨g,Subgroup.mem_top _,compare.mp he⟩

end BMSZ.Theory.GenuineCartan
