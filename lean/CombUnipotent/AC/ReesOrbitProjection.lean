import CombUnipotent.AC.ReesChooseOrbit
import CombUnipotent.AC.ReesProjectRead
import CombUnipotent.AC.ReesProjectSum

/-! # Isolating each full stabilizer class and recovering the sum
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Cayley.KS BMSZ.Analysis.SectionTen.Moment.Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] (U : α → Subgroup G) (r : G → ι → ℂ)

theorem sum_projections [Fintype α]
    (P : α → (Stabilizer.bundles U r).K →+ (Stabilizer.bundles U r).K)
    (hP : ∀ i (A : Stabilizer.Entry U r),
      P i ((Stabilizer.bundles U r).bundle A) =
        if A.base = i then (Stabilizer.bundles U r).bundle A else 0)
    (x : (Stabilizer.bundles U r).K) :
  ∑ i, P i x = x := by
  let B := Stabilizer.bundles U r
  obtain ⟨v, rfl⟩ := B.relations.mkQ_surjective x
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, Finset.sum_add_distrib, hv, hw]
  | single A n =>
    have hn : Finsupp.single A n = n • Finsupp.single A (1 : ℤ) := by
      apply Finsupp.ext
      intro j
      by_cases h : A = j
      · subst j
        simp
      · simp [h]
    have hb : ∑ i, P i ((Stabilizer.bundles U r).bundle A) =
        (Stabilizer.bundles U r).bundle A := by
      have eq (i : α) : P i ((Stabilizer.bundles U r).bundle A) =
          if (A : Stabilizer.Entry U r).base = i then (Stabilizer.bundles U r).bundle A else 0 :=
        hP i A
      rw [Finset.sum_congr rfl (fun i _ ↦ eq i)]
      simp
    rw [hn, map_zsmul]
    simp only [map_zsmul, ← Finset.smul_sum]
    exact congrArg (fun y : B.K => n • y) hb

/-- This operator retains the full representation on the selected orbit. -/
def project (i : α) : (Stabilizer.bundles U r).K →+ (Stabilizer.bundles U r).K :=
  (choose_orbit U r i).choose

theorem project_formula (i j : α) {X : Type} [AddCommGroup X] [Module ℂ X] (t : U j → X → X) :
    project U r i (Stabilizer.read U r j t) =
      if j = i then Stabilizer.read U r j t else 0 :=
  project_read U r i _ (choose_orbit U r i).choose_spec.2 j t

theorem project_ext [Fintype α] {x y : (Stabilizer.bundles U r).K}
    (h : ∀ i, project U r i x = project U r i y) : x = y := by
  have he := sum_projections U r (project U r) (fun i ↦ (choose_orbit U r i).choose_spec.2)
  exact (he x).symm.trans ((Finset.sum_congr rfl (fun i _ ↦ h i)).trans (he y))

end BMSZ.AC.Rees
