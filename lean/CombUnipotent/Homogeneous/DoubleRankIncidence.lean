import CombUnipotent.Homogeneous.DoubleRankSupport
import CombUnipotent.Homogeneous.SecondTarget

/-! # Two consecutive joint moments and a single signed path -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]
  (hd : P.IsHoweDual C) (hb : Realizes P b) (hr : R.IsHoweDual P)
  (hG : Good b xs (finrank ℂ V)) (hp : Partition (Orbit.orthogonal b) xs)
  (hw : xs.sum = finrank ℂ W)
  {i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points}
  {l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points}

/-- The two incidence conditions written entirely in terms of
signed orbit indices. No chosen representative of a row function
occurs in the definition. -/
def passes (b : Analysis.Kind) (xs : DualPart) (a : Point) (p : Signs) (z : Point) : Prop :=
  ∃ E Z, point E = a ∧ point Z = z ∧ through b xs E p Z

theorem passes_iff {E Z : SYD} {a z : Point} {p : Signs}
    (ha : point E = a) (hz : point Z = z) :
    passes b xs a p z ↔ through b xs E p Z := by
  constructor
  · rintro ⟨E',Z',he,hz',F,ht,hf,hp',hd',hl⟩
    exact ⟨F,ht,hf,hp',descent_source_label hd' (he.trans ha.symm),
      descent_label hl (hz.trans hz'.symm)⟩
  exact fun h ↦ ⟨E,Z,ha,hz,h⟩

theorem fixed_incidence (hd : P.IsHoweDual C) (hb : Realizes P b)
    (hr : DualPart.RegularDescent xs (finrank ℂ V))
    (he : ∀ k, (DualPart.momentDescent xs (finrank ℂ V)).getD k 0 = ys.getD k 0)
    {E F : SYD} {a : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
    (ha : point E = a.val) (hs : sig E = C.gradingSignature) (hj : point F = j.val) :
    (AC.incident P C a j).Nonempty ↔ Descends F E := by
  rw [padded_incident hd hb hr he hj,Descends,ha,hs]

include hd hb hr hG hp hw in
theorem joint_path :
    (∃ j : (orbitRanks P xs).points, (AC.incident R P j l).Nonempty ∧
      (AC.incident P C i j).Nonempty) ↔ passes b xs i.val P.gradingSignature l.val := by
  have hR := hb.dual hr.symm
  obtain ⟨E,_,hE,_,ha⟩ := (indices_iff (hb.dual hd) i.val).mp (orbitRanks_mem.mp i.prop)
  obtain ⟨Z,_,_,_,hz⟩ := (indices_iff hR l.val).mp (orbitRanks_mem.mp l.prop)
  have hv : DualPart.RegularDescent (doubledOrbit b xs (finrank ℂ V)) (finrank ℂ W) :=
    hw ▸ (hG.doubled_good hp).1
  rw [passes_iff ha hz]
  constructor
  · rintro ⟨j,hj,hi⟩
    obtain ⟨F,ht,hF,hc,hf⟩ := (indices_iff hb j.val).mp (orbitRanks_mem.mp j.prop)
    exact ⟨F,ht,hc,hF,(fixed_incidence hd hb hG.1 (fun _ ↦ rfl) ha hE hf).mp hi,
      (fixed_incidence hr hR hv (second_shape_eq hG hp hw) hf hF hz).mp hj⟩
  rintro ⟨F,ht,hc,hF,hi,hj⟩
  let j : (orbitRanks P xs).points :=
    ⟨point F,orbitRanks_mem.mpr ((indices_iff hb _).mpr ⟨F,ht,hF,hc,rfl⟩)⟩
  have hf : point F = j.val := rfl
  exact ⟨j,(fixed_incidence hr hR hv (second_shape_eq hG hp hw) hf hF hz).mpr hj,
    (fixed_incidence hd hb hG.1 (fun _ ↦ rfl) ha hE hf).mpr hi⟩

end BMSZ.Homogeneous
