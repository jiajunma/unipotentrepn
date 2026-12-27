import CombUnipotent.Analysis.IntegralCycleSequence

/-! # The two comparison sequences on the left term -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap
open scoped Classical

universe u
variable {S H B : Type*} [CommRing S] [AddCommGroup B] [PartialOrder B]
  {L M N : Type u} [AddCommGroup L] [Module S L] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N]
  {I : Ideal S} {v : H → L →+ L} {w : H → M →+ M} {t : H → N →+ N}
  {U A : Submodule S L} {P : Submodule S M} {T : Submodule S N}

def Seq.small (ha : Stable v A) (hu : Stable v U) (h : A ≤ U) :
    Seq (S := S) ha.restrict hu.restrict (hu.between ha).modulo where
  j := Submodule.inclusion h
  q := (A.comap U.subtype).mkQ
  inj := Submodule.inclusion_injective h
  onto := (A.comap U.subtype).mkQ_surjective
  exact := by
    rw [Submodule.ker_mkQ]
    ext x
    constructor
    · rintro ⟨x,rfl⟩
      exact x.prop
    exact fun hx ↦ ⟨⟨_,hx⟩,rfl⟩
  left _ _ := rfl
  right _ _ := rfl

def Seq.large (ha : Stable v A) (hu : Stable v U) (h : A ≤ U) :
    Seq (S := S) (hu.between ha).modulo ha.modulo hu.modulo where
  j := (A.comap U.subtype).mapQ A U.subtype le_rfl
  q := A.mapQ U LinearMap.id h
  inj := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨x,rfl⟩ := (A.comap U.subtype).mkQ_surjective x
    exact fun hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.Quotient.mk_eq_zero A).mp hx)
  onto x := by
    obtain ⟨x,rfl⟩ := U.mkQ_surjective x
    exact ⟨A.mkQ x,rfl⟩
  exact := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨x,rfl⟩ := (A.comap U.subtype).mkQ_surjective a
      exact (Submodule.Quotient.mk_eq_zero U).mpr x.prop
    obtain ⟨y,rfl⟩ := A.mkQ_surjective y
    intro hy
    have hm : y ∈ U := (Submodule.Quotient.mk_eq_zero U).mp (mem_ker.mp hy)
    exact ⟨(A.comap U.subtype).mkQ ⟨y,hm⟩,rfl⟩
  left k x := by
    obtain ⟨x,rfl⟩ := (A.comap U.subtype).mkQ_surjective x
    rfl
  right k x := by
    obtain ⟨x,rfl⟩ := A.mkQ_surjective x
    rfl

theorem annihilator_inj (j : L →ₗ[S] M) (h : Function.Injective j) :
    Module.annihilator S M ≤ Module.annihilator S L := by
  intro c hc
  exact Module.mem_annihilator.mpr fun x ↦ h (by rw [map_smul,map_zero,
    Module.mem_annihilator.mp hc])

theorem annihilator_surj (q : M →ₗ[S] N) (h : Function.Surjective q) :
    Module.annihilator S M ≤ Module.annihilator S N := by
  intro c hc
  apply Module.mem_annihilator.mpr
  intro z
  obtain ⟨x,rfl⟩ := h z
  rw [← map_smul,Module.mem_annihilator.mp hc,map_zero]

theorem multiple_iff : multiple M I = ⊥ ↔ I ≤ Module.annihilator S M := by
  rw [eq_bot_iff,multiple,Submodule.smul_le]
  exact ⟨fun h r hr ↦ Module.mem_annihilator.mpr (fun x ↦ h r hr x trivial),
    fun h r hr x _ ↦ Module.mem_annihilator.mp (h hr) x⟩

theorem power_iff {n : ℕ} : power M I n = ⊥ ↔ I^n ≤ Module.annihilator S M :=
  multiple_iff

theorem next_power {n : ℕ} (h : power M I (n+1) = ⊥) :
    power (multiple M I) I n = ⊥ := by
  rw [power_iff]
  intro c hc
  apply Module.mem_annihilator.mpr
  intro z
  apply Subtype.ext
  exact h.le (show c • z.val ∈ power M I (n+1) from by
    rw [power,pow_succ,Submodule.mul_smul]
    exact Submodule.smul_mem_smul hc z.prop)

theorem reduction (M : Type u) [AddCommGroup M] [Module S M] (I : Ideal S) :
    I ≤ Module.annihilator S (M ⧸ multiple M I) := by
  intro c hc
  apply Module.mem_annihilator.mpr
  intro z
  obtain ⟨x,rfl⟩ := (multiple M I).mkQ_surjective z
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.smul_mem_smul hc (show x ∈ (⊤ : Submodule S M) from trivial))

end BMSZ.Analysis.SectionTen.Moment.Cycle
