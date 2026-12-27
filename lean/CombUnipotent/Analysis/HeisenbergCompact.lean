import CombUnipotent.Analysis.HeisenbergCriterion

/-! # The exact obstruction to separating the two oscillator estimates -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory Real
open scoped InnerProductSpace

variable {l : ℕ}
open Implementer

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Type*} [TopologicalSpace K]
  {n m c z z' : ℕ} {t : G → Coord n} {r : G → Coord m}
  {A : Oscillator G l}

namespace Oscillator

variable {H : Type*} {T : G → Coord n} {U : H → Coord m}

def Uniform {X : Type*} (t : X → Coord n) : Prop :=
  ∃ B : ℝ, ∀ g i, |t g i| ≤ B

omit [Group G] [TopologicalSpace G] in
theorem mixed_iff :
    BddAbove (Set.range fun p : G × H ↦ mixed (T p.1) (U p.2)) ↔ Uniform T ∨ Uniform U := by
  constructor
  · rintro ⟨B,hB⟩
    by_contra hn
    unfold Uniform at hn
    push Not at hn
    obtain ⟨g,i,hi⟩ := hn.1 B
    obtain ⟨h,j,hj⟩ := hn.2 B
    have hb : mixed (T g) (U h) ≤ B := hB (Set.mem_range_self (g,h))
    have h₁ : min |T g i| |U h j| ≤ ∑ a, min |T g i| |U h a| :=
      Finset.single_le_sum (f := fun a ↦ min |T g i| |U h a|)
        (fun _ _ ↦ le_min (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
    have h₂ : (∑ a, min |T g i| |U h a|) ≤ mixed (T g) (U h) :=
      Finset.single_le_sum (f := fun b ↦ ∑ a, min |T g b| |U h a|)
        (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ le_min (abs_nonneg _) (abs_nonneg _)))
        (Finset.mem_univ i)
    exact (h₁.trans (h₂.trans hb)).not_gt (lt_min hi hj)
  · rintro (⟨B,h⟩ | ⟨B,h⟩) <;> refine ⟨∑ _ : Fin n, ∑ _ : Fin m, B, ?_⟩ <;>
      rintro _ ⟨⟨g,y⟩,rfl⟩ <;>
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    · exact (min_le_left _ _).trans (h g i)
    · exact (min_le_right _ _).trans (h y j)

omit [Group G] in
theorem uniform_iff (ht : Continuous (fun g ↦ mass (T g)))
    (hp : ∀ M, IsCompact {g | mass (T g) ≤ M}) : Uniform T ↔ CompactSpace G := by
  constructor
  · rintro ⟨B,h⟩
    have he : {g | mass (T g) ≤ ∑ _ : Fin n, B} = Set.univ :=
      Set.eq_univ_of_forall fun g ↦ Finset.sum_le_sum fun i _ ↦ h g i
    exact ⟨he ▸ hp _⟩
  · intro h
    obtain ⟨B,hB⟩ := (isCompact_range ht).bddAbove
    refine ⟨B,fun g i ↦ ?_⟩
    exact (Finset.single_le_sum (f := fun j ↦ |T g j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)).trans (hB (Set.mem_range_self g))

variable [Group H] [TopologicalSpace H] [CompactSpace K] {W : Oscillator (G × H) l}

/-- With proper continuous Cartan masses the printed product estimate
holds precisely when at least one of the two groups is compact. -/
theorem compact_iff (D : CartanFrames K W c z z' (T ∘ Prod.fst) (U ∘ Prod.snd)) (hc : 0 < c)
    (ht : Continuous (fun g ↦ mass (T g))) (hu : Continuous (fun h ↦ mass (U h)))
    (hp : ∀ M, IsCompact {g | mass (T g) ≤ M}) (hq : ∀ M, IsCompact {h | mass (U h) ≤ M}) :
    (∃ p q : Seminorm ℂ (Model l), Continuous p ∧ Continuous q ∧
      CoeffBound W.coeff p q (fun a ↦ separated c z z' (T a.1) (U a.2))) ↔
    CompactSpace G ∨ CompactSpace H := by
  exact (printed_iff D hc).trans (mixed_iff.trans
    (or_congr (uniform_iff ht hp) (uniform_iff hu hq)))

end Oscillator
end BMSZ.Analysis.Heisenberg
