import Mathlib.RingTheory.Localization.Module
import CombUnipotent.AC.ReesTorsion

/-! # The map on a punctured axis and the quotient by power torsion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Punctured
open Module BMSZ.AC

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Elementwise power torsion in kernel and cokernel. -/
def Agreement (s : R) (f : M →ₗ[R] N) : Prop :=
  (∀ x, f x = 0 → ∃ n : ℕ, s ^ n • x = 0) ∧
  ∀ y, ∃ (n : ℕ) (x : M), f x = s ^ n • y

abbrev away (s : R) (f : M →ₗ[R] N) := LocalizedModule.map (Submonoid.powers s) f

abbrev killed (s : R) (M : Type) [AddCommGroup M] [Module R M] :=
  Rees.torsion (algebraMap R (End R M) s)

theorem killed_iff (s : R) (x : M) : x ∈ killed s M ↔ ∃ n : ℕ, s ^ n • x = 0 := by
  rw [killed,Rees.torsion_iff]
  simp_rw [← map_pow,Module.algebraMap_end_apply]

theorem fraction_zero (s : R) (x : M) (u : Submonoid.powers s) :
    LocalizedModule.mk x u = 0 ↔ x ∈ killed s M := by
  rw [← LocalizedModule.zero_mk (1 : Submonoid.powers s),LocalizedModule.mk_eq,killed_iff]
  simp only [one_smul,smul_zero,Submonoid.smul_def]
  constructor
  · rintro ⟨⟨v,hv⟩,e⟩
    obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hv
    exact ⟨n,e⟩
  · rintro ⟨n,e⟩
    exact ⟨⟨_,(Submonoid.mem_powers_iff _ _).mpr ⟨n,rfl⟩⟩,e⟩

variable {s : R} {f : M →ₗ[R] N}

theorem reflects_killed (h : Agreement s f) (x : M) :
    f x ∈ killed s N ↔ x ∈ killed s M := by
  rw [killed_iff,killed_iff]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨j,hj⟩ := h.1 (s ^ k • x) (by rw [map_smul,hk])
    exact ⟨j+k,by rw [pow_add,mul_smul,hj]⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,by rw [← map_smul,hj,map_zero]⟩

theorem bijective_away (h : Agreement s f) : Function.Bijective (away s f) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    induction z using LocalizedModule.induction_on with
    | _ x u =>
      rw [away,LocalizedModule.map_mk,fraction_zero,reflects_killed h,fraction_zero]
      exact id
  · intro y
    induction y using LocalizedModule.induction_on with
    | _ y u =>
      obtain ⟨n,x,e⟩ := h.2 y
      let a : Submonoid.powers s := ⟨_,(Submonoid.mem_powers_iff _ _).mpr ⟨n,rfl⟩⟩
      refine ⟨LocalizedModule.mk x (a * u),?_⟩
      rw [away,LocalizedModule.map_mk,e]
      exact LocalizedModule.mk_cancel_common_left a u y

/-- The lattices obtained by removing power torsion may still differ
at the origin. -/
def cleaned (h : Agreement s f) : (M ⧸ killed s M) →ₗ[R] (N ⧸ killed s N) :=
  (killed s M).mapQ (killed s N) f fun x hx ↦ (reflects_killed h x).mpr hx

theorem cleaned_injective (h : Agreement s f) : Function.Injective (cleaned h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨y,rfl⟩ := (killed s M).mkQ_surjective x
  change (killed s N).mkQ (f y) = 0 → _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,reflects_killed h,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact id

theorem cleaned_power (h : Agreement s f) (y : N ⧸ killed s N) :
    ∃ (n : ℕ) (x : M ⧸ killed s M), cleaned h x = s ^ n • y := by
  obtain ⟨z,rfl⟩ := (killed s N).mkQ_surjective y
  obtain ⟨n,x,hx⟩ := h.2 z
  refine ⟨n,(killed s M).mkQ x,?_⟩
  change (killed s N).mkQ (f x) = _
  rw [hx,map_smul]

end BMSZ.Theory.LeviExtension.Punctured
