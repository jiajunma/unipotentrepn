import CombUnipotent.Orbit.LiftTerms

/-!
# Nonvanishing after induction, Lemma 10.4

The argument is termwise. Every marked diagram lying in the first
image has nonempty second lift for the doubled signature. In particular,
the result applies to every nonempty positive subcycle of that image.
-/

namespace BMSZ.Orbit.SYD
open BMSZ.Analysis (Kind)

variable {γ : RootType} {X Y : ILS} {E : SYD} {s : Kind} {xs : DualPart} {p : Signs}

theorem bd_nonempty (ho : oddFree (ordinary γ)) :
    runLift X γ p ≠ [] ↔ base X.unmark ≤ p := by
  rw [run_bd ho]
  split <;> simp_all

theorem Situation.bd_second (h : Situation (ordinary γ) xs X.unmark)
    (ho : oddFree (ordinary γ)) (hp : p.1 + p.2 = xs.sum)
    (hy : Y ∈ runLift X γ p) :
    let E := X.unmark
    let k := kappa (ordinary γ) xs.sum (cols E).sum
    runLift Y γ.dualDescent (sig E + eqPair k) ≠ [] := by
  intro E k
  have hf : orthogonal (ordinary γ) := by rw [ordinary_orthogonal, ho]
  have hs := h.good.ortho (by simp) hf
  obtain ⟨hu,hn⟩ := h.naive (Or.inl hf)
  obtain ⟨a,he,ht,hm⟩ := bd_term ho hy
  have hk : k = first xs - 1 := by simp [k,E,h.good.kappa_eq,hf]
  have hl : rows E + a.1 + a.2 = first xs := by
    have hb := base_total X.unmark
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at he
    unfold E
    omega
  have hh := h.typed.balanced (by simp [ho])
  have hq : sig E + eqPair k = eqPair ((sig E).1 + k) := by
    ext <;> simp [eqPair,E,hh]
  have hc : oddFree (ordinary γ.dualDescent) = false := by simp [ho]
  have hb : base Y.unmark = eqPair ((sig E).1 + k + 1) := by
    rw [ht,base_cons]
    ext <;> simp [eqPair] <;> unfold E at * <;> omega
  rw [hq, cm_nonempty hc hb, hm]
  unfold E at *
  simp [intPair]
  omega

theorem Situation.cm_second (h : Situation (ordinary γ) xs X.unmark)
    (ho : oddFree (ordinary γ) = false) (hp : p.1 + p.2 = xs.sum) (hb : p.1 = p.2)
    (hy : Y ∈ runLift X γ p) :
    let E := X.unmark
    let k := kappa (ordinary γ) xs.sum (cols E).sum
    runLift Y γ.dualDescent (sig E + eqPair k) ≠ [] := by
  intro E k
  have hf : orthogonal (ordinary γ) = false := by rw [ordinary_orthogonal, ho]
  have hk : k = first xs + 1 - ((cols E).sum - xs.tail.sum) := by
    simp [k,E,h.good.kappa_eq,hf]
  have hr := h.rows_eq
  have hl := h.good.le
  have hs := sum_split xs
  rw [bd_nonempty (by simp [ho])]
  rcases h.term_cases hp (fun _ ↦ hb) hy with ⟨hd,a,he,hy'⟩ | ⟨hd,a,ha,he,hy'⟩
  · rw [hy',base_cons]
    have ht := base_total E
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at he
    have hm : rows X.unmark + a.1 + a.2 ≤ k := by unfold E at *; omega
    exact ⟨Nat.add_le_add le_rfl hm, Nat.add_le_add le_rfl hm⟩
  · have hx := h.good.balanced (by omega)
    have hr' := remove_rows ha
    have ht : rows (remove X.unmark a) + 0 + 0 = k := by unfold E at *; omega
    rw [hy',base_cons,ht]
    have hv := le_of_add (remove_sig ha)
    exact ⟨Nat.add_le_add hv.1 le_rfl, Nat.add_le_add hv.2 le_rfl⟩

theorem lemma_10_4_term (h : Situation (ordinary γ) xs X.unmark)
    (hp : p.1 + p.2 = xs.sum) (hb : oddFree (ordinary γ) = false → p.1 = p.2)
    (hy : Y ∈ runLift X γ p) :
    runLift Y γ.dualDescent (sig X.unmark +
      eqPair (kappa (ordinary γ) xs.sum (cols X.unmark).sum)) ≠ [] := by
  cases ho : oddFree (ordinary γ)
  · exact h.cm_second ho hp (hb ho) hy
  · exact h.bd_second ho hp hy

/-- A nonempty positive subcycle has nonempty second image. Repeated
entries stand for positive multiplicities. -/
theorem lemma_10_4 {L : List ILS} {q : Signs} {n : ℕ}
    (hp : p.1 + p.2 = xs.sum) (hb : oddFree (ordinary γ) = false → p.1 = p.2)
    (hl : L ≠ [])
    (h : ∀ Y ∈ L, ∃ X : ILS, Situation (ordinary γ) xs X.unmark ∧ sig X.unmark = q ∧
      (cols X.unmark).sum = n ∧ Y ∈ runLift X γ p) :
    (L.flatMap fun Y ↦ runLift Y γ.dualDescent
      (q + eqPair (kappa (ordinary γ) xs.sum n))) ≠ [] := by
  obtain ⟨Y,hy⟩ := List.exists_mem_of_ne_nil L hl
  obtain ⟨X,hx,rfl,rfl,hh⟩ := h Y hy
  have hz := lemma_10_4_term hx hp hb hh
  obtain ⟨Z,hz⟩ := List.exists_mem_of_ne_nil _ hz
  exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨Y,hy,hz⟩)

/-- In both quaternionic cases, the second augmentation must be zero.
Consequently it always succeeds, including when the first has zero entries. -/
theorem lemma_10_4_quaternionic (h : Situation s xs E) (hq : quaternionic s)
    (hp : p.1 + p.2 = xs.sum) (he : base E ≤ p) :
    let k := kappa s xs.sum (cols E).sum
    let F := (p - base E) :: E
    base F = sig E + eqPair k ∧
    viaNaive s.dual F (sig E + eqPair k) basis ≠ 0 := by
  intro k F
  have hn := (h.naive (Or.inr hq)).2
  have ht := base_total E
  have hk : k = first xs := by simp [k,h.good.kappa_eq,hq]
  have hh : base F = sig E + eqPair k := by
    unfold F
    rw [base_cons]
    obtain ⟨_,_⟩ := he
    congr 2
    simp only [Prod.fst_sub,Prod.snd_sub]
    omega
  have h₀ : base F + (0,0) = sig E + eqPair k := by rw [← hh]; exact add_zero _
  refine ⟨hh,?_⟩
  rw [naive_add h₀ (ok_zero _)]
  simp [basis]

end BMSZ.Orbit.SYD
