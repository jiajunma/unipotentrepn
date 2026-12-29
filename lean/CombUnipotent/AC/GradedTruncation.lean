import CombUnipotent.AC.GrowthInputs

/-! # Dimension of the first n graded terms with zero initial filtration layer -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open BMSZ.Theory.MixedBound Symbols Fock

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

variable (F)

/-- Cumulative graded space, including the zero layer. -/
def truncation (n : ℕ) : Submodule ℂ F.Gr :=
  ⨆ i ≤ n, (F.term i).range

theorem truncation_succ (n : ℕ) :
    truncation F (n+1) = truncation F n ⊔ (F.term (n+1)).range := by
  refine le_antisymm (iSup_le fun i ↦ iSup_le fun hi ↦ ?_)
    (sup_le (iSup_le fun i ↦ iSup_le fun hi ↦
      le_iSup₂_of_le i (Nat.le_succ_of_le hi) le_rfl) (le_iSup₂_of_le _ le_rfl le_rfl))
  rcases Nat.eq_or_lt_of_le hi with rfl|h
  · exact le_sup_right
  exact le_sup_of_le_left (le_iSup₂_of_le i (Nat.le_of_lt_succ h) le_rfl)

theorem truncation_zero : truncation F 0 = ⊥ := by
  apply eq_bot_iff.mpr
  refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
  obtain rfl : i = 0 := by omega
  rintro _ ⟨x,rfl⟩
  have hx : x = 0 := Subtype.ext (by
    have h : x.val ∈ (⊥ : Submodule ℂ X) := by rw [← F.start]; exact x.prop
    rw [Submodule.mem_bot] at h
    exact h)
  rw [hx,map_zero]
  exact Submodule.zero_mem _

def extract (n : ℕ) : F.Gr →ₗ[ℂ] X ⧸ F.space n :=
  let e : F.sections →ₗ[ℂ] X :=
    { toFun := fun z ↦ z.val (n+1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  F.lower.liftQ ((F.space n).mkQ.comp e) (by
    intro z hz
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hz n))

theorem extract_term (n i : ℕ) (x : F.space i) :
    extract F n (F.term i x) = (F.space n).mkQ (if n+1 = i then x.val else 0) := rfl

theorem term_kernel (n : ℕ) :
    (F.term (n+1)).ker =
      (Submodule.inclusion (F.mono (Nat.le_succ n))).range := by
  apply le_antisymm
  · intro x hx
    have he := congrArg (extract F n) (LinearMap.mem_ker.mp hx)
    rw [extract_term,ite_eq_left rfl,map_zero] at he
    exact ⟨⟨_,(Submodule.Quotient.mk_eq_zero _).mp he⟩,rfl⟩
  rintro _ ⟨x,rfl⟩
  exact LinearMap.mem_ker.mpr (F.term_zero n _ x.prop)

theorem disjoint_term (n : ℕ) : Disjoint (truncation F n) (F.term (n+1)).range := by
  have h : truncation F n ≤ (extract F n).ker := by
    refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,extract_term,ite_eq_right (by omega),map_zero]
  rw [Submodule.disjoint_def]
  rintro _ hx ⟨x,rfl⟩
  have he := LinearMap.mem_ker.mp (h hx)
  rw [extract_term,ite_eq_left rfl] at he
  exact F.term_zero n _ ((Submodule.Quotient.mk_eq_zero _).mp he)

theorem truncation_finite (hf : ∀ i, Module.Finite ℂ (F.space i)) (n : ℕ) :
    Module.Finite ℂ (truncation F n) := by
  induction n with
  | zero => rw [truncation_zero]; infer_instance
  | succ n ih =>
    rw [truncation_succ]
    have := hf (n+1)
    infer_instance

theorem truncation_rank (hf : ∀ i, Module.Finite ℂ (F.space i)) (n : ℕ) :
    finrank ℂ (truncation F n) = finrank ℂ (F.space n) := by
  induction n with
  | zero => rw [truncation_zero,F.start,finrank_bot,finrank_bot]
  | succ n ih =>
    have := hf (n+1)
    have := truncation_finite F hf n
    have he := Submodule.finrank_sup_add_finrank_inf_eq (truncation F n) (F.term (n+1)).range
    rw [(disjoint_term F n).eq_bot,finrank_bot,add_zero,ih] at he
    rw [truncation_succ,he,add_comm,← (F.term (n+1)).finrank_range_add_finrank_ker,
      term_kernel,LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)]

end BMSZ.AC.Growth
