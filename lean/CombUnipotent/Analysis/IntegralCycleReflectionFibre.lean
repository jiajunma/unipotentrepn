import CombUnipotent.Analysis.IntegralCycleReflectionStabilizer
import CombUnipotent.Analysis.IntegralCycleAssignment
import CombUnipotent.Analysis.IntegralLeviSplit

/-! # Full stabilizer representations on the open orbit fibres of Section 8 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS OrbitFibre.Regular
open scoped Classical Fibres

universe u
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {s : PolarOrbit.Cover G C} {xs : DualPart} {O : OrbitRanks V xs}
  {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}

/-- The pullback of the entire isotropy group, including the kernel of the cover. -/
def groupAt (s : PolarOrbit.Cover G C) (O : OrbitRanks V xs) (i : O.points) : Subgroup G :=
  (Graded.isotropy C (O.matrix i)).comap s.rep

/-- Matrix entries with the vacuum character and its inverse on the cover. -/
def coordinates (s : PolarOrbit.Cover G C) (g : G) : Coordinate V ⊕ Bool → ℂ :=
  Sum.elim (Infinitesimal.point (s.rep g).toLinearMap)
    (fun b ↦ if b then s.vacuum g else s.vacuum g⁻¹)

abbrev full (s : PolarOrbit.Cover G C) (O : OrbitRanks V xs) : Fibres O.points :=
  bundles (groupAt s O) (coordinates s)

theorem fixed (i : O.points) (g : groupAt s O i) :
    (s.rep g.val⁻¹).conj (O.matrix i) = O.matrix i := by
  have hg : s.rep g.val ∈ Graded.isotropy C (O.matrix i) := g.prop
  rw [map_inv]
  apply (s.rep g.val).conj.symm_apply_eq.mpr
  symm
  apply LinearMap.ext
  intro z
  change s.rep g.val (O.matrix i ((s.rep g.val).symm z)) = _
  rw [← hg.2.commute,LinearEquiv.apply_symm_apply]

def representation (d : Compatible s v) (i : O.points) :
    groupAt s O i →* Module.End ℂ (Fibre M (O.matrix i)) where
  toFun g := d.fibre (fixed i g)
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := (multiple M (point (O.matrix i)).asIdeal).mkQ_surjective z
    exact congrArg (multiple M (point (O.matrix i)).asIdeal).mkQ (d.one x)
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := (multiple M (point (O.matrix i)).asIdeal).mkQ_surjective z
    exact congrArg (multiple M (point (O.matrix i)).asIdeal).mkQ (d.mul g.val h.val x)

theorem pull {ι κ X : Type*} [AddCommGroup X] [Module ℂ X]
    (e : ι → κ) {f : (ι → ℂ) → X} (h : Expression f) :
    Expression (fun z : κ → ℂ ↦ f (z ∘ e)) := by
  induction h with
  | pure p x => simpa only [MvPolynomial.eval_rename] using
      Expression.pure (MvPolynomial.rename e p) x
  | add _ _ ha hb => exact ha.add hb

theorem regular (ha : d.Algebraic) (i : O.points) :
    Polynomial (groupAt s O) (coordinates s) (representation d i) := by
  intro z
  let P := multiple M (point (O.matrix i)).asIdeal
  obtain ⟨x,rfl⟩ := P.mkQ_surjective z
  obtain ⟨f,hf,he⟩ := ha x
  have h := (pull (Sum.inl : Coordinate V → Coordinate V ⊕ Bool) hf).post
    (P.mkQ.restrictScalars ℂ)
  refine ⟨_,Expression.smul (Scalar.coord (Sum.inr false)) h,fun g ↦ ?_⟩
  change s.vacuum g.val⁻¹ • P.mkQ (f (Infinitesimal.point (s.rep g.val).toLinearMap)) =
    P.mkQ (v g.val x)
  rw [he,Compatible.twist_apply,map_smul_of_tower,← mul_smul,← map_mul,inv_mul_cancel,
    map_one,one_smul]

/-- A reduced reading is used only for finite algebraic modules. -/
def term (d : Compatible s v) (i : O.points) : (full s O).K :=
  if h : d.Algebraic ∧ Module.Finite (Poly V) M then
    let _ := h.2
    let _ := finite_fibre M (O.matrix i)
    ofAction (regular h.1 i)
  else 0

theorem term_eq [Module.Finite (Poly V) M] (ha : d.Algebraic) (i : O.points) :
    let _ := finite_fibre M (O.matrix i)
    term d i = ofAction (regular ha i) :=
  dite_eq_left ⟨ha,inferInstance⟩

theorem term_zero [Subsingleton M] (d : Compatible s v) (i : O.points) : term d i = 0 := by
  unfold term
  split
  · exact ofAction_zero _
  rfl

theorem term_nonneg (d : Compatible s v) (i : O.points) : 0 ≤ term d i := by
  unfold term
  split
  · rename_i h
    have := h.2
    have := finite_fibre M (O.matrix i)
    exact ofAction_nonneg _
  exact le_rfl

theorem weak_term [Module.Finite (Poly V) M] (ha : d.Algebraic) (i : O.points) :
    (full s O).weak (term d i) = Finsupp.single i (finrank ℂ (Fibre M (O.matrix i)) : ℤ) := by
  have := finite_fibre M (O.matrix i)
  rw [term_eq ha i]
  exact weak_ofAction _

variable [FiniteDimensional ℂ V] {L N : Type u} [AddCommGroup L] [Module (Poly V) L]
  [Module ℂ L] [IsScalarTower ℂ (Poly V) L] [AddCommGroup N] [Module (Poly V) N]
  [Module ℂ N] [IsScalarTower ℂ (Poly V) N] {u₀ : G → L →+ L} {u₂ : G → N →+ N}
  {d₀ : Compatible s u₀} {d₂ : Compatible s u₂}

theorem term_add [IsNoetherian (Poly V) M] (J : Indexed s O)
    (e : Seq (S := Poly V) u₀ v u₂) (h₀ : d₀.Algebraic) (ha : d.Algebraic)
    (h₂ : d₂.Algebraic) (hi : output C xs ≤ Module.annihilator (Poly V) M) (i : O.points) :
    term d i = term d₀ i + term d₂ i := by
  have := isNoetherian_of_injective e.j e.inj
  have := Module.Finite.of_surjective e.q e.onto
  have := finite_fibre L (O.matrix i)
  have := finite_fibre M (O.matrix i)
  have := finite_fibre N (O.matrix i)
  rw [term_eq ha i,term_eq h₀ i,term_eq h₂ i]
  exact ofAction_add _ _ _ (e.fibre d₀ d d₂ (J.slice i) (O.column i i.prop) hi
    (ι := Subtype.val) (fixed i))

def reduced (J : Indexed s O) : Reduced.{u} s xs (full s O).K where
  value d := ∑ i : O.points, term d i
  zero d := Finset.sum_eq_zero (fun i _ ↦ term_zero d i)
  pos d _ _ := Finset.sum_nonneg (fun i _ ↦ term_nonneg d i)
  add e _ _ _ h₀ ha h₂ hi := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ term_add J e h₀ ha h₂ hi i)

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
