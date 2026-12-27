import CombUnipotent.MYD.DoubleMap

/-! # Positive subcycles in Lemma 10.4

The order is the coefficientwise order on the free abelian group.
A positive subcycle need not come with a choice of a presentation by a list.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
open scoped Classical
variable {s : Kind} {xs : DualPart} {p q : Signs} {v w : MarkedCycle} {n : ℕ}
  {γ : RootType} {x y : MarkedPoint}

/-- A marked diagram with coefficient one is a positive cycle. -/
theorem generator_pos (E : ILS) : 0 < generator E :=
  lt_of_le_of_ne (Finsupp.single_nonneg.mpr (by decide)) (Ne.symm (by simp [generator]))

theorem support_positive (h : 0 ≤ w) (hy : y ∈ w.support) : 0 < w y :=
  lt_of_le_of_ne ((Finsupp.le_def.mp h) y) (Ne.symm (Finsupp.mem_support_iff.mp hy))

/-- A linear map whose values on the support are positive has positive total
image on a nonzero positive input. -/
theorem map_positive (f : MarkedCycle →ₗ[ℤ] MarkedCycle)
    (hw : 0 < w) (hh : ∀ y ∈ w.support, 0 < f (Finsupp.single y 1)) : 0 < f w := by
  nth_rw 1 [← expansion w]
  rw [map_sum]
  refine Finset.sum_pos ?_ (Finsupp.support_nonempty_iff.mpr hw.ne')
  intro y hy
  rw [map_zsmul]
  exact smul_pos (support_positive hw.le hy) (hh y hy)

/-- Recover a contributing source for any point of a positive subcycle,
even if some other summands cancel. -/
theorem support_source (f : MarkedCycle →ₗ[ℤ] MarkedCycle)
    (hw : 0 ≤ w) (hle : w ≤ f v) (hy : y ∈ w.support) :
    ∃ x ∈ v.support, y ∈ (f (Finsupp.single x 1)).support := by
  have he : 0 < f v y := lt_of_lt_of_le (support_positive hw hy) (Finsupp.le_def.mp hle y)
  rw [← expansion v, map_sum, sum_apply] at he
  obtain ⟨x,hx,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero he.ne'
  refine ⟨x,hx,Finsupp.mem_support_iff.mpr ?_⟩
  intro hz
  rw [map_zsmul, smul_apply, hz, smul_zero] at hu
  exact hu rfl

theorem sum_generator_pos (L : List ILS) (h : L ≠ []) :
    0 < (L.map generator).sum := by
  apply List.sum_pos
  · intro c hc
    obtain ⟨E,_,rfl⟩ := List.mem_map.mp hc
    exact generator_pos E
  · simpa using h

theorem support_generator (L : List ILS) (h : y ∈ (L.map generator).sum.support) :
    ∃ Y ∈ L, Y.marked = y := by
  by_contra! hn
  apply Finsupp.mem_support_iff.mp h
  clear h
  induction L with
  | nil => rfl
  | cons E L ih =>
    rw [List.map_cons, List.sum_cons, add_apply,
      ih (fun X hx ↦ hn X (List.mem_cons_of_mem _ hx)),add_zero]
    exact Finsupp.single_eq_of_ne (Ne.symm (hn E List.mem_cons_self))

/-- Lemma 10.4 on the ordinary integral cycle group. -/
theorem lemma_10_4_ordinary (h : Sources (ordinary γ) xs n q v)
    (hp : p.1 + p.2 = xs.sum) (hb : oddFree (ordinary γ) = false → p.1 = p.2)
    (hw : 0 < w) (hle : w ≤ linearTheta γ p.1 p.2 v) :
    let t := q + eqPair (kappa (ordinary γ) xs.sum n)
    0 < linearTheta γ.dualDescent t.1 t.2 w := by
  intro t
  apply map_positive _ hw
  intro y hy
  obtain ⟨x,hx,he⟩ := support_source _ hw.le hle hy
  obtain ⟨X,rfl,hX,rfl,rfl⟩ := h x hx
  rw [← generator, theta_generator] at he
  obtain ⟨Y,hY,rfl⟩ := support_generator _ he
  change 0 < linearTheta γ.dualDescent t.1 t.2 (generator Y)
  rw [theta_generator]
  exact sum_generator_pos _ (lemma_10_4_term hX hp hb hY)

/-- Lemma 10.4 for both quaternionic types. -/
theorem lemma_10_4_star (h : Sources s xs n q v)
    (hq : quaternionic s) (hp : p.1 + p.2 = xs.sum)
    (hw : 0 < w) (hle : w ≤ starLift s p v) :
    0 < starLift s.dual (q + eqPair (kappa s xs.sum n)) w := by
  apply map_positive _ hw
  intro y hy
  obtain ⟨x,hx,he⟩ := support_source _ hw.le hle hy
  obtain ⟨X,rfl,hX,rfl,rfl⟩ := h x hx
  rw [← generator, starLift_generator, viaNaive] at he
  split at he
  · next hh =>
    let F := (p - base X.unmark) :: X.unmark
    have hy' : y = (positive F).marked := by
      rw [putMarks_basis, generator] at he
      simpa using he
    have hh' := (lemma_10_4_quaternionic hX hq hp hh.1).1
    subst y
    rw [← generator, starLift_generator, positive_unmark]
    have eq : base F + (0,0) =
        sig X.unmark + eqPair (kappa s xs.sum (cols X.unmark).sum) := by
      rw [show (0,0) = (0 : Signs) by rfl, add_zero]
      exact hh'
    rw [naive_add eq (ok_zero _), putMarks_basis]
    exact generator_pos _
  · simp at he

end BMSZ.Orbit.MYD
