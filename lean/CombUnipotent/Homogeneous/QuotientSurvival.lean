import CombUnipotent.Homogeneous.QuotientRank
import CombUnipotent.Analysis.IntegralMarkSurvival

/-! # Exactly when the quotient (4.18) of an admissible line survives -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}

variable {A : AC.Generator s ys} {v : AC.KGroup (dualCover t) xs} {χ : G → ℂ}

theorem relations_iff (t : Cover H P) (hf : f ∈ AC.incident P C A.base j)
    (ha : ∀ g y, A.action g y = χ g.val • y) (hn : finrank ℂ A.space = 1) :
    AC.relations A f = ⊥ ↔ Survives s f χ := by
  constructor
  · intro h l
    have : Nontrivial A.space := Module.finrank_pos_iff.mp (show 0 < finrank ℂ A.space by omega)
    obtain ⟨x,hx⟩ := exists_ne (0 : A.space)
    let g : Stabilizer.groupAt s (orbitRanks C ys) A.base :=
      ⟨l.val,AC.Joint.source_mem hf (s.stabilizer_matches t l)⟩
    have hm : s.vacuum g.val • A.action g x - x ∈ AC.relations A f :=
      Submodule.subset_span ⟨g,l.prop,x,rfl⟩
    rw [h,Submodule.mem_bot,sub_eq_zero,ha,← mul_smul] at hm
    exact (smul_left_injective ℂ hx) (hm.trans (one_smul ℂ x).symm)
  intro h
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,x,rfl⟩
  have he : s.vacuum g.val * χ g.val = 1 := h ⟨g.val,hg⟩
  rw [ha,← mul_smul,he,one_smul,sub_self]
  exact Submodule.zero_mem _

theorem summand_nonzero_at (h : AC.Summand A t j v) (hf : f ∈ AC.incident P C A.base j)
    (ha : ∀ g y, A.action g y = χ g.val • y) (hn : finrank ℂ A.space = 1) :
    v ≠ 0 ↔ Survives s f χ := by
  obtain ⟨B,hj,rfl,hq⟩ := h.2 f hf
  have hb : JointQuotient A j f B := ⟨hj,hq⟩
  exact (hb.nonzero_iff hn).trans (relations_iff t hf ha hn)

theorem summand_nonzero_iff (h : AC.Summand A t j v)
    (ha : ∀ g y, A.action g y = χ g.val • y) (hn : finrank ℂ A.space = 1) :
    v ≠ 0 ↔ ∃ f ∈ AC.incident P C A.base j, Survives s f χ := by
  constructor
  · intro hv
    obtain ⟨f,hf⟩ := Classical.byContradiction fun he ↦ hv (h.1 he)
    exact ⟨f,hf,(summand_nonzero_at h hf ha hn).mp hv⟩
  rintro ⟨f,hf,hs⟩
  exact (summand_nonzero_at h hf ha hn).mpr hs

end BMSZ.Homogeneous
