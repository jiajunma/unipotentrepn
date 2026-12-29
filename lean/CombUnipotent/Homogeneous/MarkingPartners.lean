import CombUnipotent.Homogeneous.MarkingAssembly

/-! # Recovering the target marking from all matching partners -/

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

open Orbit.MYD _root_.ILS
variable {γ : RootType} {E F : ILS} {η : G →* ℂ} {ν : H →* ℂ}
  {a : (source C xs).points}
  {e : Cycle.Datum s ((source C xs).matrix a)}
  {d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j)}
  {v : AC.KGroup (dualCover t) xs}
  {m : MarkedCycle}

variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hv : Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature)
  (ht : AC.ClassicalCover t) (hb : Realizes P b)
  (hc : Correction (dualCover t) ν)

include hd hb hc

/-- At a surviving line the probe test is equivalent to the complete target
marking. Every nonempty orthogonal row factor is tested. -/
theorem marking_probe_iff (hf : f ∈ AC.incident P C a j)
    (hk : ker f = ker (P.momentLeft C f))
    (d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j))
    (he : ∀ (k : Stabilizer.groupAt (dualCover t) (orbitRanks P xs) j) (g : G),
      s.Matches t f g k.val → d.action k.val = t.vacuum k.val * s.vacuum g * e.action g)
    (hF : Fits P ((orbitRanks P xs).matrix j) F) (ht : MYD.Typed b F) :
    F.marked = Stabilizer.encode ((orbitRanks_placed P xs).index (dualCover t)) hb hc ⟨j,d⟩ ↔
      ProbeSigns s t ν e.action F f := by
  let J := (orbitRanks_placed P xs).index (dualCover t)
  obtain ⟨U,⟨r⟩,hu,ht',hl⟩ := Cycle.Datum.spec hb (J.slice j)
    ((orbitRanks P xs).column j j.prop).nilpotent hc d
  have hm {k : H} {g : G} (h : s.Matches t f g k) :
      d.action k = t.vacuum k * s.vacuum g * e.action g :=
    he ⟨k,AC.Joint.target_mem hf h⟩ g h
  change F.marked = Cycle.Datum.label _ _ _ _ d ↔ _
  rw [← hl]
  constructor
  · intro hh n c hD _ g k hg _ hp
    rw [hf.2.1] at hp
    unfold ProbeValue
    rw [← hm hg,(cell_eq n).mp (marked_eq.mp hh n) c hp.sign]
    exact r.probe hp hD
  intro h
  let T := J.tests j
  have hpat : pattern T F = pattern T U := by
    funext i
    have ha := (T.active _).mp i.prop
    have hn : cell F i.val.1 i.val.2 ≠ 0 := Int.natAbs_pos.mp
      ((hF _ _ ha.2.2.1).symm ▸ ha.2.2.2)
    have hp : Probe P (P.momentLeft C f) (t.rep (T.lift i)) i.val.1 i.val.2 := by
      rw [hf.2.1]
      exact T.probe i
    obtain ⟨g,hg,hp'⟩ := partner_of_central hd hf.1 hk s hp.toCentral
    have hv' := h _ _ ha.1 hn g (T.lift i) hg hp' hp
    unfold ProbeValue at hv'
    apply bit_inj
    rw [pattern_bit,pattern_bit]
    apply mul_left_cancel₀ (char_nonzero ν (T.lift i))
    exact (hv'.symm.trans (hm hg).symm).trans (r.probe (T.probe i) ha.1)
  rw [← diagram_pattern T hb hu hF ht,hpat,diagram_pattern T hb hu hu ht']

end BMSZ.Homogeneous
