import CombUnipotent.Annihilator.HighestWeight
import CombUnipotent.Annihilator.Quotients

/-! # The cyclic highest vector in a simple quotient

The left ideal need only be proper. This step works for every Verma
parameter, without any assumption of integrality or a finite dimension.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Wall BMSZ.Theory

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem simple_quotient_iff (ν : B.Weight) :
    (∃ M : Fibre D.U, R.IsSimpleQuotient ν M) ↔ R.relations ν ≠ ⊤ := by
  constructor
  · rintro ⟨M, _, v, hv, hle, _⟩ h
    have he : M.d 1 v = 0 := hle (show 1 ∈ R.relations ν by rw [h]; trivial)
    exact hv (by simpa using he)
  · intro hn
    obtain ⟨I, hc, hi⟩ := (eq_top_or_exists_le_coatom (R.relations ν)).resolve_left hn
    letI : IsSimpleModule D.U (D.U ⧸ I) := isSimpleModule_iff_isCoatom.mpr hc
    have hq (u : D.U) : u • I.mkQ 1 = I.mkQ u := by
      rw [← I.mkQ.map_smul, smul_eq_mul, mul_one]
    refine ⟨differentiated D.U (D.U ⧸ I), simple_differentiated D.U (D.U ⧸ I),
      I.mkQ 1, ?_, ?_, ?_⟩
    · intro h
      change I.mkQ 1 = 0 at h
      apply hc.1
      apply top_unique
      intro u _
      exact (Submodule.Quotient.mk_eq_zero I).mp (show I.mkQ u = 0 by rw [← hq, h, smul_zero])
    · intro u hu
      change u • I.mkQ 1 = 0
      rw [hq, Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero I).mpr (hi hu)
    · intro x
      obtain ⟨u, rfl⟩ := I.mkQ_surjective x
      exact ⟨u, hq u⟩

theorem generator_weight {ν : B.Weight} {M : Fibre D.U} {v : M.V}
    (h : R.relations ν ≤ PBW.relations M v) (X : B.b) :
    M.d (D.gen X.val) v = (ν - R.rho) (B.pr X) • v := by
  have e : M.d (D.gen X.val - algebraMap ℂ D.U ((ν - R.rho) (B.pr X))) v = 0 :=
    h (Submodule.subset_span (Set.mem_range_self X))
  rw [map_sub, LinearMap.sub_apply, M.d.commutes, sub_eq_zero] at e
  exact e

theorem shifted_generator {δ : B.Weight} {M : Fibre D.U} {v : M.V}
    (h : R.relations (δ + R.rho) ≤ PBW.relations M v) (H : B.h) :
    M.d (D.gen H.val) v = δ H • v := by
  have e := R.generator_weight h ⟨H.val, B.le H.prop⟩
  rw [B.fixes, add_sub_cancel_right] at e
  exact e

end BMSZ.Counting.Continuation.AV.Flag.Roots
