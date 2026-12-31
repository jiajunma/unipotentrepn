import CombUnipotent.Theory.DistributionPfaffian
import CombUnipotent.Theory.SectionOriented

/-! # The orientation in the positive very even orthogonal case from the central parameter -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation
open scoped TensorProduct

namespace Langlands
variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {G M : Type} [Group G] [Group M]
    {u : AmbientInduction D C h z L}
    {p : Sheet D (C.Unip xs s z)} {a : p.system.Oriented}

open SmoothInduction CharacterSpace

namespace OrientedSections
variable {d : Branch u e (R := C.Residual xs s z)
      (fun x (y : {y // a.first y}) ↦ p.system.lies x y.val) M G} (j : OrientedSections u p a d)
    {S : Stage} (v : Position C S s z) (r : S.rows = xs)
    (F : Central.Parameters D S)

def inclusion : G →* S.G := v.group.symm.toMonoidHom.comp d.reading.subgroup

omit hClifford hCharacterIndependent hCharacterAdditive hNormalizedTrace in
include v r in
theorem nonzero (ht : TwoOrbits xs s) : F.χ F.F.w ≠ 0 := by
  have he : goodRows S.rows .D = [] := by
    rw [r]
    have hw := ht.2.2
    rw [ht.1] at hw
    exact hw
  have hp := (Pfaffian.zeros_iff _).mpr (very_even_good_empty.mpr he)
  exact (F.split (by intro _;omega)).mpr
    ⟨.inl (v.kind.trans ht.1),by rw [r];exact ht.2.1,he⟩

variable (det : ∀ g, j.δ (v.group g) = Central.det S g)
    (line : ∀ i x y, S.dirs.curve i (x+y) = S.dirs.curve i x * S.dirs.curve i y)

omit hCharacterIndependent hNormalizedTrace in
include j line in
theorem lift (x : L.model.U) (y : C.Residual xs s z) (i : S.dirs.generators) :
    ∃ a : ℝ → G, ∀ t, inclusion (d := d) v (a t) = S.dirs.curve i t := by
  let R := j.flag x y
  let := R.gTop
  let := R.hTop
  have h (t : ℝ) : j.δ (v.group (S.dirs.curve i t)) = 1 := by
    rw [← add_halves t,line i,map_mul,map_mul,R.kernel.square]
  choose a ha using fun t ↦ (R.kernel.range _).mp (h t)
  refine ⟨a,fun t ↦ ?_⟩
  change v.group.symm (d.reading.subgroup (a t)) = _
  rw [ha,v.group.symm_apply_apply]

omit hCharacterIndependent hNormalizedTrace in
include r det line in
theorem disjoint (A : F.Action) (b : PfaffianBlock F (inclusion (d := d) v) d.basis)
    (ht : TwoOrbits xs s) (x : L.model.U) (y : C.Residual xs s z) :
    d.basis.DisjointPull j.f := by
  let g := v.group.symm j.t
  have ho : Central.det S g = -1 := by rw [← det,show v.group g = j.t from
    v.group.apply_symm_apply j.t,j.odd]
  refine b.separate A (nonzero v r F ht) ho (j.lift v line x y) ?_
  intro h
  change v.group.symm (d.reading.subgroup (j.f h)) =
    g * v.group.symm (d.reading.subgroup h) * g⁻¹
  rw [j.conjugate,map_mul,map_mul,map_inv]

include r det line in
theorem oriented (A : F.Action) (b : PfaffianBlock F (inclusion (d := d) v) d.basis)
    (ht : TwoOrbits xs s) (hc : Connected D {y // a.first y} xs s z .I)
    (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)
    (len : ∀ x v, GoodCoinvariant.Length d.p.target.category (j.ind x v).Y) :
    TraceCases u :=
  .oriented ht p a hc hr d (fun x y ↦ j.model (j.disjoint v r F det line A b ht x y) x y (len x y))

end OrientedSections
end Langlands

end BMSZ.Theory
