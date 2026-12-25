import CombUnipotent.Orbit.InducedClasses

/-! # Uniqueness of the linear induction with the Appendix A matrix rule -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module ClassicalSpace Analysis SYD RealClasses

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} (hp : Isotropic C P) {s : Kind} {xs : DualPart}

/-- All choices of source representatives and stable slices at once. -/
def MatrixRule (s : Kind) (xs : DualPart) (F : OrbitCycle hp.adapted.space xs →ₗ[ℤ]
    OrbitCycle C (induceComplex s (finrank ℂ P) xs)) : Prop :=
  ∀ (N : Module.End ℂ (middle C P)) (hn : RealElement hp.adapted.space N) (hc : HasColumns N xs)
    (L : Submodule ℂ (middle C P)), Slice hp.adapted.space N L →
    hp.InducedCycle s hc L (F (Finsupp.single (ofMatrix hn hc) 1))

theorem matrixRule_iff (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hb : second xs ≤ finrank ℂ P)
    {F : OrbitCycle hp.adapted.space xs →ₗ[ℤ] OrbitCycle C (induceComplex s (finrank ℂ P) xs)} :
    hp.MatrixRule s xs F ↔ F = hp.orbitMap s xs := by
  refine ⟨fun h ↦ ?_,?_⟩
  · have he (v : RealClasses hp.adapted.space xs) :
        F (Finsupp.single v 1) = hp.orbitMap s xs (Finsupp.single v 1) := by
      induction v using Quotient.inductionOn with
      | _ x =>
        obtain ⟨hn,hc⟩ := x.prop
        obtain ⟨L,hl⟩ := hn.slice (hp.adapted.row hs)
        exact (hp.induced_iff hs hk hb hn hc hl).mp (h _ hn hc L hl)
    apply Finsupp.lhom_ext
    intro v a
    have ht := congrArg (a • ·) (he v)
    rwa [← map_smul,← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one] at ht
  · rintro rfl N hn hc L hl
    exact (hp.induced_iff hs hk hb hn hc hl).mpr rfl

/-- The linear map is determined by the matrix condition alone.
Identifying the representative locus with the open orbits, and
parabolic induction of representations, are separate questions. -/
theorem induction_unique (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hb : second xs ≤ finrank ℂ P) :
    ∃! F, hp.MatrixRule s xs F := by
  exact ⟨hp.orbitMap s xs,(hp.matrixRule_iff hs hk hb).mpr rfl,
    fun _ h ↦ (hp.matrixRule_iff hs hk hb).mp h⟩

theorem induction_formula (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hb : second xs ≤ finrank ℂ P)
    {F : OrbitCycle hp.adapted.space xs →ₗ[ℤ] OrbitCycle C (induceComplex s (finrank ℂ P) xs)}
    (hf : hp.MatrixRule s xs F) :
    Function.Injective F ∧ ∀ m, encode (F m) = inductionMap s (finrank ℂ P) (encode m) := by
  rw [(hp.matrixRule_iff hs hk hb).mp hf]
  exact ⟨hp.orbitMap_injective hs hk hb,hp.encode_map hs hk hb⟩

end BMSZ.Orbit.Isotropic
