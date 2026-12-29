import CombUnipotent.Homogeneous.PartnerSquare

/-! # A nonzero joint quotient is the prescribed entry of an admissible line -/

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

include hd hr hv ht hb in
theorem JointQuotient.admissible (h : JointQuotient A j f B)
    (hf : f ∈ AC.incident P C A.base j)
    (e : Cycle.Datum s ((orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).matrix A.base))
    (ha : ∀ g v, A.action g v = e.action g.val • v)
    (hn : finrank ℂ A.space = 1) [Nontrivial B.space] :
    ∃ d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j),
      B = Stabilizer.entry (Stabilizer.line_regular d) := by
  have hh := h.choose
  subst j
  have hp := h.partner hf ha
  exact square_entry_line (dual_classical ht) hb B
    (((orbitRanks_placed P xs).index (dualCover t)).slice B.base) (h.rank hn)
    (hp.genuine ht e.action_one) (partner_square hd hr hv hf e hp)

variable (e : Cycle.Datum s ((orbitRanks C ys).matrix i))

abbrev lineGenerator : AC.Generator s ys := Stabilizer.entry (Stabilizer.line_regular e)

theorem lineGenerator_rank : finrank ℂ (lineGenerator e).space = 1 := by
  change finrank ℂ (Fin (finrank ℂ ℂ) → ℂ) = 1
  rw [finrank_pi,Fintype.card_fin,finrank_self]

theorem lineGenerator_scalar (g : Stabilizer.groupAt s (orbitRanks C ys) i)
    (v : (lineGenerator e).space) :
    (lineGenerator e).action g v = e.action g.val • v := by
  change Stabilizer.coords ℂ (e.action g.val • (Stabilizer.coords ℂ).symm v) = _
  rw [map_smul]
  exact congrArg (fun u : Fin (finrank ℂ ℂ) → ℂ ↦ e.action g.val • u)
    ((Stabilizer.coords ℂ).apply_symm_apply v)

end BMSZ.Homogeneous
