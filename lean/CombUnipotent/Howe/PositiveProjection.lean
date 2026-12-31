import CombUnipotent.Howe.PositiveSlice

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}

/-- An endomorphism preserving two complementary spaces commutes with projection. -/
theorem commute_projection (h : IsCompl S R) (T : Module.End ℂ X)
    (hS : ∀ x ∈ S, T x ∈ S) (hR : ∀ x ∈ R, T x ∈ R) :
    Commute (S.projection R h) T := by
  change S.projection R h * T = T * S.projection R h
  ext x
  change S.projection R h (T x) = T (S.projection R h x)
  have hTPS : T (S.projection R h x) ∈ S :=
    hS _ (Submodule.projection_apply_mem h x)
  have hfix : S.projection R h (T (S.projection R h x)) =
      T (S.projection R h x) := by
    exact Submodule.projection_apply_left h
      ⟨T (S.projection R h x), hTPS⟩
  have hTR : T (x - S.projection R h x) ∈ R :=
    hR _ (Submodule.sub_projection_mem h x)
  have hkill : S.projection R h (T (x - S.projection R h x)) = 0 :=
    (Submodule.projection_apply_eq_zero_iff h).mpr hTR
  have hadd : T (S.projection R h x) + T (x - S.projection R h x) = T x := by
    rw [← map_add]
    congr 1
    abel
  calc
    S.projection R h (T x) =
        S.projection R h (T (S.projection R h x) +
          T (x - S.projection R h x)) := by rw [hadd]
    _ = S.projection R h (T (S.projection R h x)) +
          S.projection R h (T (x - S.projection R h x)) := by
      rw [map_add]
    _ = T (S.projection R h x) + 0 := by rw [hfix, hkill]
    _ = T (S.projection R h x) := add_zero _

end BMSZ.AC.PositiveQuotient
