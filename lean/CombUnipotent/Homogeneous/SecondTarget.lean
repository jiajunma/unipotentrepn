import CombUnipotent.Homogeneous.NaiveSurjection

/-! # The second target orbit above a specified intermediate matrix -/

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
variable {U K : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Group K]
  {R : ClassicalSpace U} {r : Cover K R} {zs : DualPart}
  (hd : P.IsHoweDual C) (hb : Realizes P b)
  (hr : R.IsHoweDual P)
  (hG : Good b xs (finrank ℂ V)) (hp : Partition (Orbit.orthogonal b) xs)
  (hn : 2 ≤ xs.sum)
  (hz : R.gradingSignature = C.gradingSignature + eqPair (kappa b xs.sum (finrank ℂ V)))
  {a : (source C xs).points}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
include hG hp in
theorem second_shape_eq (hw : xs.sum = finrank ℂ W) (k : ℕ) :
    (DualPart.momentDescent (doubledOrbit b xs (finrank ℂ V)) (finrank ℂ W)).getD k 0 =
      xs.getD k 0 := by
  rw [← hw,hG.doubled_descent hp,getD_pad]

include hd hb hG hp hn in
theorem incident_diagram (hi : (AC.incident P C a j).Nonempty) :
    ∃ F, point F = j.val ∧ SecondDiagram b xs (finrank ℂ V) C.gradingSignature F := by
  let J := (orbitRanks_placed P xs).index (dataCover P b)
  have ht := typed hb (J.slice j) (J.fits j)
  have hc := shape_of_fit (J.slice j) ((orbitRanks P xs).column j j.prop) (J.fits j)
  obtain ⟨Z,hZ,_⟩ := incident_source_label hd hG.1 hb hi
  have he := (descend_some (J.base j).unmark C.gradingSignature).mp (by
    rw [hZ]
    rfl)
  exact ⟨_,J.signed j,second_diagram hG hp hn ht hc C.gradingSignature_sum he⟩

include hd hb hr hG hp hn hz in
theorem second_target (hi : (AC.incident P C a j).Nonempty) :
    ∃ l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points,
      (AC.incident R P j l).Nonempty ∧
      ∀ k, (AC.incident R P k l).Nonempty → k = j := by
  obtain ⟨F,hf,Z,ht,hs,he,hdesc⟩ := incident_diagram hd hb hG hp hn hi
  have hR := hb.dual hr.symm
  let l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points :=
    ⟨point Z,orbitRanks_mem.mpr ((indices_iff hR _).mpr ⟨Z,ht,he.trans hz.symm,hs,rfl⟩)⟩
  have hw := ((orbitRanks P xs).column _ j.prop).size
  have hu : DualPart.RegularDescent (doubledOrbit b xs (finrank ℂ V)) (finrank ℂ W) :=
    hw ▸ (hG.doubled_good hp).1
  have hc := second_shape_eq hG hp hw
  have hj : (AC.incident R P j l).Nonempty := by
    apply (padded_incident hr hR hu hc (show point Z = l.val from rfl)).mpr
    have hf' := (indices_iff hb j.val).mp (orbitRanks_mem.mp j.prop)
    obtain ⟨E,_,hE,_,hE'⟩ := hf'
    have hsf := (fc_sig_congr (hf.trans hE'.symm)).2.trans hE
    rw [← hsf,← hf]
    exact hdesc
  exact ⟨l,hj,fun _ hk ↦ padded_unique hr hR hu hc hk hj⟩

end BMSZ.Homogeneous
