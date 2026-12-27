import CombUnipotent.Unitary.TowerPath
import CombUnipotent.Fock.Example

/-! # Unitary rectangular PUPs and the ordinary tensor incidence test -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD

variable {t : PUP} {F E : SYD} {c : Bool} {xs : DualPart} {cv : Bool}

/-- A rectangular partition always has a good choice of covering group. -/
theorem rectangular_parity (k m : ℕ) :
    ∃ b, TypeA.Good b (List.replicate k m) := by
  let xs := List.replicate k m
  refine ⟨decide (m % 2 ≠ xs.sum % 2),fun x hx ↦ ?_⟩
  rw [(List.mem_replicate.mp hx).2]
  change m % 2 = (xs.sum + (decide _).toNat) % 2
  by_cases h : m % 2 = xs.sum % 2 <;> simp [h]
  omega

theorem rectangular_input (a : Signs) (n : ℕ) (ha : 0 < a.1 + a.2) :
    ∃ t : PUP, t.signData = Profile.rectangle a n ∧
      t.shape.colLens = List.replicate (n+3) (a.1+a.2) := by
  let xs := List.replicate (n+3) (a.1+a.2)
  obtain ⟨b,hb⟩ := rectangular_parity (n+3) (a.1+a.2)
  have hs : xs.SortedGE := by simp [xs,List.sortedGE_iff_pairwise,List.pairwise_replicate]
  have hp : ∀ k ∈ xs, 0 < k := by
    intro k hk
    exact (List.mem_replicate.mp hk).2.symm ▸ ha
  let μ := diagram xs hs
  have hc : μ.colLens = xs := YoungDiagram.colLens_ofColLens hp
  let o : Signed μ := ⟨Profile.rectangle a n,(Profile.rectangle_cols a n).trans hc.symm⟩
  exact ⟨⟨μ,b,(unitaryEquiv μ).symm o,by rw [hc]; exact hb⟩,
    congrArg Subtype.val ((unitaryEquiv μ).apply_symm_apply o),hc⟩

theorem rectangular_failure (a : Signs) (n : ℕ) (ha : a.1 ≠ a.2) :
    ∃ t : PUP, t.shape.colLens = List.replicate (n+3) (a.1+a.2) ∧
      Path true t (Profile.rectangle a n) ∧ ¬∃ F, Path false t F := by
  obtain ⟨t,he,hc⟩ := rectangular_input a n (by omega)
  refine ⟨t,hc,corrected_path.mpr he.symm,?_⟩
  simp_rw [path_iff,he]
  exact Profile.rectangle_no_room a n ha

theorem same_path (t : PUP) :
    Path false t t.signData ↔ ∀ i, 2 ≤ i%4 →
      (powers t.signData i).1 = (powers t.signData i).2 :=
  path_iff.trans (Profile.same_iff _)

open UnitaryFock in
theorem dot_dot_r :
    Path true painting signs ∧ ¬∃ F, Path false painting F := by
  refine ⟨corrected_path.mpr UnitaryFock.signed.symm,?_⟩
  simp_rw [path_iff,UnitaryFock.signed]
  exact Profile.rectangle_no_room (1,0) 0 (by decide)

end BMSZ.TypeA.Induction
