import CombUnipotent.Analysis.IntegralCompareSpace

/-! # Comparing two good filtrations by finite generation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {F G : Layers V X}
variable {H K D : Type*} [Group H] [Group K] [Fintype D] [TopologicalSpace X]
  {P : Paths V H D} {i : K →* H} {t : H → X →L[ℂ] X}

variable (hF : Good P i t F) (hG : Good P i t G)
include hF hG

theorem bounded_sequence (z : F.sections) (N : ℕ) :
    ∃ k, ∀ n < N, z.val n ∈ G.space k := by
  induction N with
  | zero => exact ⟨0,fun _ h ↦ False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := hG.exhaustive _ ((hF.exhausts _).mpr ⟨n,z.prop.1 n⟩)
    refine ⟨max k l,fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
    · exact G.mono (le_max_left _ _) (hk j h)
    · exact G.mono (le_max_right _ _) hl

theorem exists_fits (z : F.sections) : ∃ k, Fits z G k := by
  obtain ⟨N,hN⟩ := z.prop.2
  obtain ⟨k,hk⟩ := bounded_sequence hF hG z N
  refine ⟨(k:ℤ),fun n ↦ ?_⟩
  rcases le_or_gt n 0 with h|h
  · rw [readZ_zero _ h]
    exact Submodule.zero_mem _
  unfold readZ level
  rcases lt_or_ge n.toNat N with hn|hn
  · exact G.mono (by omega : k ≤ (n+k).toNat) (hk n.toNat hn)
  · rw [hN _ hn]
    exact Submodule.zero_mem _

theorem compare_exhausts (ha : F.act = G.act) : ⨆ k, F.compare G ha k = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  obtain ⟨k,hk⟩ := exists_fits hF hG z
  exact Submodule.mem_iSup_of_mem k ((mem_compare ha).mpr (related_some.mpr ⟨z,rfl,hk⟩))

theorem compare_top (ha : F.act = G.act) : ∃ k, F.compare G ha k = ⊤ := by
  have := hF.good
  have hc : IsCompactElement (⊤ : Submodule (Poly V) F.Gr) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  have hd : Directed (· ≤ ·) (F.compare G ha) := (compare_mono ha).directed_le
  have hs : DirectedOn (· ≤ ·) (Set.range (F.compare G ha)) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    obtain ⟨c,hc⟩ := hd a b
    exact ⟨_,⟨c,rfl⟩,hc⟩
  obtain ⟨_,⟨k,rfl⟩,hle⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp hc
    _ (Set.range_nonempty _) hs (compare_exhausts hF hG ha).ge
  exact ⟨k,top_unique hle⟩

end BMSZ.Analysis.SectionTen.Moment.Layers
