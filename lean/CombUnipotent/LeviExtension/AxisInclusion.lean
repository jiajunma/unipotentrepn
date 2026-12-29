import CombUnipotent.LeviExtension.AxisBlock
import CombUnipotent.LeviExtension.AxisLocalization

/-! # The actual inclusion of the two modules modulo a parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Punctured
open Module

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

abbrev multiples (t : R) (M : Type) [AddCommGroup M] [Module R M] :=
  (algebraMap R (End R M) t).range

theorem multiple_zero (t : R) (x : M) :
    (multiples t M).mkQ x = 0 ↔ ∃ y, t • y = x := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

def inclusion (t : R) (L : Submodule R M) :
    (L ⧸ multiples t L) →ₗ[R] (M ⧸ multiples t M) :=
  (multiples t L).mapQ _ L.subtype <| by
    rintro _ ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩

theorem inclusion_mk (t : R) (L : Submodule R M) (x : L) :
    inclusion t L ((multiples t L).mkQ x) = (multiples t M).mkQ x.val := rfl

variable {s t : R} {L : Submodule R M}

theorem Covers.agree (h : Covers s t L) : Agreement s (inclusion t L) := by
  constructor
  · intro x hx
    obtain ⟨y,rfl⟩ := (multiples t L).mkQ_surjective x
    rw [inclusion_mk,multiple_zero] at hx
    obtain ⟨z,hz⟩ := hx
    obtain ⟨n,hn⟩ := h.cancel (show t • z ∈ L from hz.symm ▸ y.prop)
    refine ⟨n,?_⟩
    rw [← map_smul,multiple_zero]
    refine ⟨⟨_,hn⟩,Subtype.ext ?_⟩
    change t • s ^ n • z = s ^ n • y.val
    rw [smul_comm,hz]
  · intro x
    obtain ⟨y,rfl⟩ := (multiples t M).mkQ_surjective x
    obtain ⟨n,z,hz⟩ := h.power y
    refine ⟨n,(multiples t L).mkQ ⟨_,hz⟩,?_⟩
    have he := (multiple_zero t (t • z)).mpr ⟨z,rfl⟩
    rw [inclusion_mk]
    change (multiples t M).mkQ (s ^ n • y - t • z) = _
    rw [map_sub,map_smul,he,sub_zero]

/-- The map on each axis is the localization of the inclusion on
quotients by the other parameter. -/
def equivalence (h : Covers s t L) :
    LocalizedModule (Submonoid.powers s) (L ⧸ multiples t L) ≃ₗ[Localization (Submonoid.powers s)]
      LocalizedModule (Submonoid.powers s) (M ⧸ multiples t M) :=
  LinearEquiv.ofBijective (away s (inclusion t L)) (bijective_away h.agree)

theorem equivalence_mk (h : Covers s t L) (x : L) (a : Submonoid.powers s) :
    equivalence h (LocalizedModule.mk ((multiples t L).mkQ x) a) =
      LocalizedModule.mk ((multiples t M).mkQ x.val) a :=
  LocalizedModule.map_mk _ (inclusion t L) _ _

end BMSZ.Theory.LeviExtension.Punctured
