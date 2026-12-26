import CombUnipotent.Orbit.FullInduction
import CombUnipotent.Orbit.LeviRadical

/-! # Construction (9.33) over the product orbit plus the nilradical -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Levi Zariski

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V}
  {T : Module.End ℂ V} {xs ys bs : DualPart} {o : Bool} {k : ℕ}

omit [FiniteDimensional ℂ V] in
theorem zero_columns (hd : finrank ℂ V = k) : HasColumns (0 : Module.End ℂ V) [k] := by
  rintro (_|n)
  · simp [hd]
  · rw [powerRank,zero_pow (by omega : n+1 ≠ 0),range_zero,finrank_bot]
    simp

theorem diagram_ranks {h : xs.SortedGE} {g : ys.SortedGE}
    (he : diagram xs h = diagram ys g) (i : ℕ) : ranks xs i = ranks ys i := by
  induction i with
  | zero => rw [ranks_zero,ranks_zero,← card_diagram h,he,card_diagram]
  | succ i ih =>
    rw [ranks_step,ranks_step ys,← column_diagram h i,he,column_diagram] at ih
    exact Nat.add_left_cancel ih

namespace Isotropic
variable (hp : Isotropic C P)
  {A : Module.End ℂ P} {N : Module.End ℂ (middle C P)}

/-- The full classical product orbit plus the strictly lowering matrices. -/
def fullSet (A : Module.End ℂ P) (N : Module.End ℂ (middle C P)) :
    Set (Module.End ℂ V) :=
  {S | ∃ (a : P ≃ₗ[ℂ] P) (N' : Module.End ℂ (middle C P)), FullOrbit hp.adapted.space N N' ∧
    ∃ X ∈ strict C P, S = hp.diagonal (a.conj A) N' + X}

theorem fullSet_eq (ha : HasColumns A bs) (hn : N ∈ hp.adapted.space.g)
    (hc : HasColumns N xs) : hp.fullSet A N = locus C P xs bs := by
  ext S
  rw [hp.locus_iff]
  constructor
  · rintro ⟨a,N',ho,hX⟩
    exact ⟨_,_,ha.conj a,ho.skew hn,ho.columns hc,hX⟩
  rintro ⟨A',N',ha',hn',hc',hX⟩
  obtain ⟨a,hh⟩ := (Jordan.similar_iff ha).mpr ha'
  have he : a.conj A = A' := by
    apply LinearMap.ext
    intro x
    change a (A (a.symm x)) = A' x
    rw [← hh,a.apply_symm_apply]
  exact ⟨a,N',(nilpotent_isometry rfl hn hn' hc).mpr hc',by rwa [he]⟩

theorem full_induction (he : C.ε = if o then 1 else -1)
    (ha : HasColumns A bs) (hn : N ∈ hp.adapted.space.g) (hc : HasColumns N xs) :
    ContainsOpen C T (hp.fullSet A N) ↔ T ∈ C.g ∧ HasColumns T (glInduce o xs bs) := by
  rw [hp.fullSet_eq ha hn hc]
  exact cm_iff (hc.partition hn he) ha.sorted he (Set.Subset.refl _)
    ⟨_,hp.diagonal_skew A hn,hp.diagonal_flag A hn hc ha⟩ (fun _ ↦ fibre_le)

theorem full_translate (he : C.ε = if o then 1 else -1)
    (ha : HasColumns A bs) (hn : N ∈ hp.adapted.space.g) (hc : HasColumns N xs) :
    ContainsOpen C T {S | ∃ X ∈ strict C P, S = hp.diagonal A N + X} ↔
      T ∈ C.g ∧ HasColumns T (glInduce o xs bs) := by
  have h : hp.diagonal A N ∈ locus C P xs bs :=
    ⟨hp.diagonal_skew A hn,hp.diagonal_flag A hn hc ha⟩
  rw [← fibre_translate h.1]
  exact cm_iff (hc.partition hn he) ha.sorted he (fibre_le h) ⟨_,fibre_mem h.1 P⟩
    (fun _ hu _ hv ↦ ⟨hv.1,hv.2.trans hu.2⟩)

/-- Existence and uniqueness as an orbit, with no assumed CM formula. -/
theorem full_unique (he : C.ε = if o then 1 else -1)
    (ha : HasColumns A bs) (hn : N ∈ hp.adapted.space.g) (hc : HasColumns N xs) :
    ∃ T, ContainsOpen C T (hp.fullSet A N) ∧
      ∀ S, ContainsOpen C S (hp.fullSet A N) ↔ FullOrbit C T S := by
  have h := hc.partition hn (show hp.adapted.space.ε = if o then 1 else -1 from he)
  obtain ⟨T,ht,ht'⟩ := (glInduce_spec h bs).valid.matrix he (by
    rw [(glInduce_spec h bs).size,glRaw_sum,hc.size,ha.size,hp.dimension])
  refine ⟨T,(hp.full_induction he ha hn hc).mpr ⟨ht,ht'⟩,fun S ↦ ?_⟩
  rw [hp.full_induction he ha hn hc]
  exact ⟨fun ⟨hs,h'⟩ ↦ (nilpotent_isometry rfl ht hs ht').mpr h',
    fun g ↦ ⟨g.skew ht,g.columns ht'⟩⟩

/-- The three-column rule of §9.6 under (9.34). The ambient
classical group acts through all complex isometries. -/
theorem eq_9_33 (he : C.ε = if o then 1 else -1)
    (hn : N ∈ hp.adapted.space.g) (hc : HasColumns N xs)
    (hd : finrank ℂ P = k) (hk : 0 < k) (hl : second xs ≤ k) :
    ContainsOpen C T (hp.fullSet 0 N) ↔ T ∈ C.g ∧ HasColumns T (induce o k xs) := by
  rw [hp.full_induction he (zero_columns hd) hn hc]
  have h := glInduce_zero (hc.partition hn (o := o) he) hk hl
  exact and_congr_right fun _ ↦ ⟨fun f i ↦ (f i).trans (diagram_ranks h i),
    fun f i ↦ (f i).trans (diagram_ranks h.symm i)⟩

end Isotropic
end BMSZ.Orbit
