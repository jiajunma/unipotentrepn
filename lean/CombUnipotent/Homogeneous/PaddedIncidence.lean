import CombUnipotent.Homogeneous.SecondDiagram

/-! # Incidence over a descent with trailing zero columns -/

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
  {A : AC.Generator s ys} {B : AC.Generator (dualCover t) xs}
  {v : AC.KGroup (dualCover t) xs}
  {L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs}

open Stabilizer

open SYD
variable (hd : P.IsHoweDual C) (hb : Realizes P b)
  (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hs : ∀ n, (DualPart.momentDescent xs (finrank ℂ V)).getD n 0 = ys.getD n 0)
  {F E Z : SYD} {i' : (orbitRanks C ys).points}

theorem descent_label (h : Descends Z E) (he : point F = point Z) :
    Descends F E := by
  exact (show CutTail (sig E - sig Z.tail) E F from
    ⟨h.cut.1,(point_tail he).trans h.cut.2⟩).descends

include hd hb hr hs in
theorem padded_incident (he : point F = j.val) :
    (AC.incident P C i j).Nonempty ↔
    ∃ Z, descend? F C.gradingSignature = some Z ∧ point Z = i.val := by
  let J := (orbitRanks_placed P xs).index (dataCover P b)
  let I := (orbitRanks_placed C ys).index (dataCover C b.dual)
  have hc := (orbitRanks C ys).column i i.prop
  have hc' : HasColumns ((orbitRanks C ys).matrix i)
      (DualPart.momentDescent xs (finrank ℂ V)) :=
    HalfFlag.of_height hc.nilpotent (fun n ↦ (hs n).trans (hc.height n))
  have h : (AC.incident P C i j).Nonempty ↔
      Descends (J.base j).unmark (I.base i).unmark :=
    regular_incidence hb hd (J.slice j) (I.slice i) ((orbitRanks P xs).column j j.prop)
      hc' hr (J.fits j) (I.fits i) (typed hb (J.slice j) (J.fits j))
        (typed (hb.dual hd) (I.slice i) (I.fits i))
  have ht := he.trans (J.signed j).symm
  rw [h,signature_eq (I.slice i) hc.nilpotent (I.fits i),← I.signed i]
  exact ⟨fun H ↦ descent_label H ht, fun H ↦ descent_label H ht.symm⟩

include hd hb hr hs in
theorem padded_unique (hi : (AC.incident P C i j).Nonempty)
    (hi' : (AC.incident P C i' j).Nonempty) : i = i' := by
  let J := (orbitRanks_placed P xs).index (dataCover P b)
  obtain ⟨F,hF,hf⟩ := (padded_incident hd hb hr hs (J.signed j)).mp hi
  obtain ⟨E,hE,he⟩ := (padded_incident hd hb hr hs (J.signed j)).mp hi'
  obtain rfl := Option.some.inj (hF.symm.trans hE)
  exact Subtype.ext (hf.symm.trans he)

end BMSZ.Homogeneous
