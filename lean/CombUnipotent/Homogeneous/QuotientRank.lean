import CombUnipotent.Homogeneous.QuotientLine

/-! # A rank test for nonzero joint quotients of a line -/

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

variable {A : AC.Generator s ys} {B : AC.Generator (dualCover t) xs}

theorem entry_nonzero_iff (D : AC.Generator t xs) :
    (Stabilizer.full t (orbitRanks P xs)).bundle D ≠ 0 ↔ Nontrivial D.space := by
  constructor
  · intro h
    by_contra hh
    have := not_nontrivial_iff_subsingleton.mp hh
    exact h (Stabilizer.bundle_zero D)
  intro hn h
  have he := ((Stabilizer.full t (orbitRanks P xs)).weak_bundle D).symm
  erw [h,map_zero,Finsupp.single_eq_zero] at he
  exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := D.space)).ne') he

theorem JointQuotient.nonzero_iff (h : JointQuotient A j f B) (ha : finrank ℂ A.space = 1) :
    (Stabilizer.full (dualCover t) (orbitRanks P xs)).bundle B ≠ 0 ↔ AC.relations A f = ⊥ := by
  rw [entry_nonzero_iff]
  obtain ⟨_,q,hq,he,_⟩ := h
  have hh := LinearMap.finrank_range_add_finrank_ker q
  rw [range_eq_top.mpr hq,finrank_top,he,ha] at hh
  rw [← Module.finrank_pos_iff (R := ℂ),← Submodule.finrank_eq_zero]
  omega

theorem JointQuotient.equivalence (h : JointQuotient A j f B)
    (ha : finrank ℂ A.space = 1)
    (hb : (Stabilizer.full (dualCover t) (orbitRanks P xs)).bundle B ≠ 0) :
    ∃ q : A.space ≃ₗ[ℂ] B.space, ∃ hj : B.base = j,
      ∀ (k : Stabilizer.groupAt (dualCover t) (orbitRanks P xs) j)
        (g : Stabilizer.groupAt s (orbitRanks C ys) A.base), s.Matches t f g.val k.val →
        ∀ x, B.atBase hj k (q x) = (t.vacuum k.val * s.vacuum g.val) • q (A.action g x) := by
  have he := (h.nonzero_iff ha).mp hb
  obtain ⟨hj,q,hq,hk,hd⟩ := h
  exact ⟨LinearEquiv.ofBijective q ⟨ker_eq_bot.mp (hk.trans he),hq⟩,hj,hd⟩

end BMSZ.Homogeneous
