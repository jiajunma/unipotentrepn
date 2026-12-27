import CombUnipotent.Analysis.IntegralCycleFamilyLeg

/-! # Invariance of the marked reading under terminal zero columns -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {C : ClassicalSpace V} {xs ys : DualPart} {s : PolarOrbit.Cover G C}
  {η : G →* ℂ} {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}
  (h : ∀ i, (xs.drop i).sum = (ys.drop i).sum)

theorem padded (xs : DualPart) (i : ℕ) :
    (xs.drop i).sum = ((first xs :: second xs :: xs.tail.tail).drop i).sum := by
  match xs, i with
  | [], 0 | [], 1 | [], _ + 2 | [_], 0 | [_], 1 | [_], _ + 2 =>
    simp [first,second]
  | _ :: _ :: _, _ => rfl

include h

omit [FiniteDimensional ℂ V] in
theorem same_ideal (C : ClassicalSpace V) : output C xs = output C ys := by
  ext f
  change (∀ x ∈ C.p, Moment.Below x xs → ev x f = 0) ↔
    (∀ x ∈ C.p, Moment.Below x ys → ev x f = 0)
  simp only [Moment.Below,h]

theorem same_points (C : ClassicalSpace V) :
    (orbitRanks C xs).points = (orbitRanks C ys).points := by
  ext j
  rw [orbitRanks_mem,orbitRanks_mem]
  simp only [indices,Set.mem_ofPred_eq,HasColumns,h]

theorem same_matrix (C : ClassicalSpace V) :
    (orbitRanks C xs).matrix = (orbitRanks C ys).matrix := by
  funext j
  let f := fun p : Module.End ℂ V → Prop ↦ if e : ∃ x, p x then e.choose else 0
  change f (fun x ↦ x ∈ C.p ∧ HasColumns x xs ∧
    ∃ E : ILS, Fits C x E ∧ SYD.point E.unmark = j) =
    f (fun x ↦ x ∈ C.p ∧ HasColumns x ys ∧
    ∃ E : ILS, Fits C x E ∧ SYD.point E.unmark = j)
  simp only [HasColumns,h]

omit h in
theorem same_reduced (hn : Normal s η) (d : Polarized.Compatible s v)
    {O : OrbitRanks V xs} {R : OrbitRanks V ys} (p : Placed C O) (q : Placed C R)
    (hp : O.points = R.points) (hm : O.matrix = R.matrix) :
    ((p.index s).reduced hn).value d = ((q.index s).reduced hn).value d := by
  cases O
  cases R
  cases hp
  cases hm
  rfl

variable {K : Type*} {ρ : K → G} {r : ℕ} {d : Polarized.Compatible s v}

theorem same_value (hn : Normal s η) (hρ : Covers s ρ)
    [IsNoetherian (Poly V) M] (ha : d.Algebraic) (hm : power M (output C xs) r = ⊥) :
    ((((orbitRanks_placed C xs).index s).reduced hn).associated hρ).value (v ∘ ρ) =
      ((((orbitRanks_placed C ys).index s).reduced hn).associated hρ).value (v ∘ ρ) := by
  let B := ((orbitRanks_placed C xs).index s).reduced hn
  let D := ((orbitRanks_placed C ys).index s).reduced hn
  let X := ((B.associated hρ).via ρ)
  let Y := ((D.associated hρ).via ρ)
  have hi := same_ideal h C
  have hx : X.valid v := valid_iff.mpr ⟨inferInstance,⟨r,hm⟩,v,rfl,d,ha⟩
  have hy : Y.valid v := valid_iff.mpr ⟨inferInstance,⟨r,hi ▸ hm⟩,v,rfl,d,ha⟩
  have hp := preserve d xs
  change X.value v = Y.value v
  rw [Associated.powers hx hp r hm,Associated.powers hy hp r hm]
  apply Finset.sum_congr rfl
  intro n _
  have : Module.Finite (Poly V) (power M (output C xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have hz := layer_killed M (output C xs) n
  change (B.associated hρ).value (hp.action n ∘ ρ) =
    (D.associated hρ).value (hp.action n ∘ ρ)
  rw [B.thin hρ (ha.layer hp n) (Associated.valid_layer hx hp n) hz,
    D.thin hρ (ha.layer hp n) (Associated.valid_layer hy hp n) (hi.ge.trans hz)]
  exact same_reduced hn _ (orbitRanks_placed C xs) (orbitRanks_placed C ys)
    (same_points h C) (same_matrix h C)

omit h [FiniteDimensional ℂ V] in
theorem same_admissible (d : Polarized.Compatible s v) {I J : Ideal (Poly V)}
    (e : I = J) (u : Preserves v I) (z : Preserves v J) (n : ℕ) (x : Module.End ℂ V)
    (h : FibreAdmissible (d.layer u n) x) : FibreAdmissible (d.layer z n) x := by
  cases e
  exact h

/-- Reconstruct the admissible pair on the second descent, including when
the intermediate partition was written as a single column. -/
theorem reindex {S : ClassicalGroup} (a : S.CoverData)
    {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {u : S.G →* (X →L[ℂ] X)} {w : MarkedCycle} (z : onOrbit a xs u w) :
    onOrbit a ys u w := by
  obtain ⟨hw,F,f,hf,hx⟩ := z
  obtain ⟨hN,⟨n,hh⟩,v,he,d,hd⟩ := valid_iff.mp hf
  rw [← he] at hx
  have hn := shared_normal S
  have hc := shared_correction S
  have hρ := shared_covers a
  obtain ⟨hp,_,hl⟩ := below_pair (index S xs) (kind S) hc hn hρ hd hh hx le_rfl
    (fun i ↦ hw.weak_le_one i)
  have hz : (((index S ys).reduced hn).associated hρ).value (v ∘ compact a.standard.line) = w :=
    (same_value h hn hρ hd hh).symm.trans (paired_unique (index S xs) (kind S) hc hp hx rfl)
  have hi := same_ideal h S.space
  have hi' : power F.Gr (output S.space ys) n = ⊥ := hi ▸ hh
  refine ⟨hw,F,f,valid_iff.mpr ⟨hN,⟨n,hi'⟩,v,he,d,hd⟩,?_⟩
  rw [← he,← hz]
  apply pair_associated (index S ys) hn (kind S) hc hρ hd hi'
  intro m hm i
  have hj : i.val ∈ (orbitRanks S.space xs).points := (same_points h S.space).symm ▸ i.prop
  rw [← same_matrix h S.space]
  exact same_admissible d hi (preserve d xs) (preserve d ys) m _
    (hl m hm ⟨i.val,hj⟩)

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
