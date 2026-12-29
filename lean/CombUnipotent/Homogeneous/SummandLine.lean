import CombUnipotent.Homogeneous.QuotientSurvival

/-! # Lemma 8.23 on each target orbit with its full stabilizer character -/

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

variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hv : Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature)
  {p x : Module.End ℂ W} {y : Module.End ℂ V} {k : ℂ → H}

variable (ht : AC.ClassicalCover t) (hb : Realizes P b)
  {A : AC.Generator s (DualPart.momentDescent xs (finrank ℂ V))}
  {B : AC.Generator (dualCover t) xs}

variable {a : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points}
  (e : Cycle.Datum s ((orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).matrix a))
  {v : AC.KGroup (dualCover t) xs}

include hd hr hv ht hb

theorem summand_character (h : AC.Summand (lineGenerator e) t j v)
    (hf : f ∈ AC.incident P C a j) (hn : v ≠ 0) :
    ∃ d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j), v = Stabilizer.atom d ∧
      ∀ (k : Stabilizer.groupAt (dualCover t) (orbitRanks P xs) j) (g : G),
        s.Matches t f g k.val → d.action k.val = t.vacuum k.val * s.vacuum g * e.action g := by
  obtain ⟨B,hj,he,hq⟩ := h.2 f hf
  have hB : JointQuotient (lineGenerator e) j f B := ⟨hj,hq⟩
  have : Nontrivial B.space := (entry_nonzero_iff B).mp (he ▸ hn)
  have hp := hB.partner hf (lineGenerator_scalar e)
  obtain ⟨d,hd⟩ := hB.admissible hd hr hv ht hb hf e (lineGenerator_scalar e)
    (lineGenerator_rank e)
  subst B
  refine ⟨d,he,fun k g hm ↦ ?_⟩
  have : Nontrivial (lineGenerator d).space :=
    Module.finrank_pos_iff.mp (by rw [lineGenerator_rank]; exact zero_lt_one)
  obtain ⟨x,hx⟩ := exists_ne (0 : (lineGenerator d).space)
  exact smul_left_injective ℂ hx ((lineGenerator_scalar d k x).symm.trans (hp k g hm x))

/-- The class in (4.19) is either zero or the class of a single admissible line
on the specified target orbit. -/
theorem summand_admissible (h : AC.Summand (lineGenerator e) t j v) :
    v = 0 ∨ ∃ d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j),
      v = Stabilizer.atom d := by
  by_cases hn : v = 0
  · exact Or.inl hn
  obtain ⟨f,hf,_⟩ := (summand_nonzero_iff h (lineGenerator_scalar e)
    (lineGenerator_rank e)).mp hn
  obtain ⟨d,he,_⟩ := summand_character hd hr hv ht hb e h hf hn
  exact Or.inr ⟨d,he⟩

theorem summand_cone (h : AC.Summand (lineGenerator e) t j v) :
    v ∈ Stabilizer.admissibleCone (dualCover t) (orbitRanks P xs) := by
  rcases summand_admissible hd hr hv ht hb e h with rfl|⟨d,rfl⟩
  · exact AddSubmonoid.zero_mem _
  exact Stabilizer.atom_mem d

end BMSZ.Homogeneous
