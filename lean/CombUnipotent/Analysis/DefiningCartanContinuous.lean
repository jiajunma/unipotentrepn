import CombUnipotent.Analysis.DefiningCartan

/-! # Continuity recovered from all power sums on compact boxes -/

noncomputable section
namespace BMSZ.Analysis.Weights
open Real Finset Topology

variable {m c z : ℕ}

theorem continuous_moments (c z : ℕ) : Continuous (moments (m := m) c z) := by
  apply continuous_pi
  intro k
  apply continuous_finsetSum
  rintro (⟨i,j,_|_⟩|l) _
  all_goals simp only [axis,pm,ite_true,Bool.false_eq_true,ite_false]; fun_prop

theorem le_moment (hc : 0 < c) (z : ℕ) (t : Coord m) (ht : ∀ i, 0 ≤ t i)
    (i : Fin m) : t i ≤ moments c z t 1 := by
  have h : exp (2 * t i) ≤ moments c z t 1 := by
    let x : Axes m c z := .inl (i,⟨0,hc⟩,true)
    have hx : axis t x = t i := rfl
    rw [← hx]
    simpa only [moments,pow_one] using single_le_sum
      (f := fun j : Axes m c z ↦ exp (2 * axis t j) ^ (1 : ℕ))
      (fun _ _ ↦ by positivity) (mem_univ x)
  exact le_trans (by linarith [add_one_le_exp (2 * t i),ht i] : t i ≤ exp (2 * t i)) h

theorem continuous_of_moments {X : Type*} [TopologicalSpace X] {t : X → Coord m}
    (hc : 0 < c) (ht : ∀ x, Antitone (t x)) (hp : ∀ x i, 0 ≤ t x i)
    (h : Continuous fun x ↦ moments c z (t x)) : Continuous t := by
  classical
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let B := moments c z (t x) 1 + 1
  let K : Set (Coord m) := Set.Icc 0 (fun _ ↦ B) ∩ {v | Antitone v}
  have hK : IsCompact K := by
    apply isCompact_Icc.inter_right
    have he : {v : Coord m | Antitone v} =
        ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {v : Coord m | v j ≤ v i} := by
      ext v
      simp [Antitone]
    rw [he]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply j) (continuous_apply i)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → ℕ → ℝ := fun u ↦ moments c z u.val
  have hf : IsClosedEmbedding f :=
    ((continuous_moments c z).comp continuous_subtypeVal).isClosedEmbedding
      (fun u v he ↦ Subtype.ext
        (moments_injective hc u.property.2 v.property.2 u.property.1.1 v.property.1.1 he))
  let U := {y | moments c z (t y) 1 ≤ B}
  have hu : U ∈ 𝓝 x := by
    have hh := ((continuous_apply 1).comp h).continuousAt (x := x)
    exact hh.eventually (ge_mem_nhds (show moments c z (t x) 1 < B by unfold B; linarith))
  let g : U → K := fun y ↦ ⟨t y.val,⟨hp y.val,
    fun i ↦ (le_moment hc z _ (hp y.val) i).trans y.property⟩,ht y.val⟩
  have hg : Continuous g := hf.isInducing.continuous_iff.mpr (h.comp continuous_subtypeVal)
  have hu' : ContinuousOn t U := continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtypeVal.comp hg)
  exact hu'.continuousAt hu

end BMSZ.Analysis.Weights
