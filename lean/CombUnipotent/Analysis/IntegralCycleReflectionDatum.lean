import CombUnipotent.Analysis.IntegralCycleReflectionAdmissible
import CombUnipotent.Analysis.IntegralLeviDatum

/-!
# Admissible orbit data as elements of the full bundle group

Corollary 8.24 supplies a nonnegative sum of admissible data.
The weak ranks control which summands can occur, without any
uniqueness hypothesis on the presentation of the class.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS OrbitFibre.Regular
open scoped Classical Fibres

universe u
variable {G V : Type} {K : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart} {O : OrbitRanks V xs}
  {i : O.points}

theorem central_at (g : groupAt s O i) : Central C (O.matrix i) (s.rep g.val) :=
  (show s.rep g.val ∈ Graded.isotropy C (O.matrix i) from g.prop).2

def lineAction (e : Datum s (O.matrix i)) : groupAt s O i →* Module.End ℂ ℂ where
  toFun g := e.action g.val • 1
  map_one' := by change e.action 1 • _ = _; rw [e.action_one,one_smul]
  map_mul' g h := by
    change e.action (g.val * h.val) • _ = _
    rw [e.action_mul (central_at g) (central_at h),smul_mul_assoc,mul_smul_comm,
      one_mul,smul_smul]

theorem line_regular (e : Datum s (O.matrix i)) :
    Polynomial (groupAt s O) (coordinates s) (lineAction e) := by
  intro x
  obtain ⟨p,hp⟩ := e.polynomial
  have h := pull (Sum.inl : Coordinate V → Coordinate V ⊕ Bool) (Expression.pure p x)
  refine ⟨_,Expression.smul (Scalar.coord (Sum.inr false)) h,fun g ↦ ?_⟩
  let a : Graded.isotropy C (O.matrix i) := ⟨s.rep g.val,s.compact _,central_at g⟩
  change s.vacuum g.val⁻¹ • (ev a.val.toLinearMap p • x) = e.action g.val • x
  rw [← hp a]
  have ha : e.twist a = s.vacuum g.val * e.action g.val :=
    (unvacuum_at _ (central_at g)).symm
  rw [ha,mul_smul,← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]

def atom (e : Datum s (O.matrix i)) : (full s O).K := ofAction (line_regular e)

theorem weak_atom (e : Datum s (O.matrix i)) :
    (full s O).weak (atom e) = Finsupp.single i 1 := by
  refine (weak_ofAction (line_regular e)).trans ?_
  rw [finrank_self,Nat.cast_one]

theorem trace_atom (e : Datum s (O.matrix i)) (g : groupAt s O i) :
    traceAt (atom e) i g = e.action g.val := by
  rw [traceAt,atom,character_ofAction]
  change LinearMap.trace ℂ ℂ (e.action g.val • (1 : Module.End ℂ ℂ)) = _
  rw [map_smul,LinearMap.trace_one,finrank_self,Nat.cast_one,smul_eq_mul,mul_one]

/-- The nonnegative integral span in Corollary 8.24. Repetition is allowed. -/
def admissibleCone (s : PolarOrbit.Cover G C) (O : OrbitRanks V xs) :
    AddSubmonoid (full s O).K :=
  AddSubmonoid.closure {x | ∃ (i : O.points) (e : Datum s (O.matrix i)), x = atom e}

theorem atom_mem (e : Datum s (O.matrix i)) : atom e ∈ admissibleCone s O :=
  AddSubmonoid.subset_closure ⟨i,e,rfl⟩

theorem positive_atom {Y : (full s O).K} (hy : Y ∈ admissibleCone s O) (i : O.points) :
    0 ≤ Y ∧ (0 < (full s O).weak Y i → ∃ e : Datum s (O.matrix i), atom e ≤ Y) := by
  induction hy using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j,e,rfl⟩ := hx
    refine ⟨ofAction_nonneg (line_regular e),fun hp ↦ ?_⟩
    have hj : j = i := by
      by_contra h
      rw [weak_atom,Finsupp.single_eq_of_ne (Ne.symm h)] at hp
      exact lt_irrefl _ hp
    subst j
    exact ⟨e,le_rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨add_nonneg hx.1 hy.1,fun hp ↦ ?_⟩
    rw [map_add,add_apply] at hp
    rcases lt_or_ge 0 ((full s O).weak x i) with h|h
    · obtain ⟨e,he⟩ := hx.2 h
      exact ⟨e,he.trans (le_add_of_nonneg_right hy.1)⟩
    obtain ⟨e,he⟩ := hy.2 (by omega)
    exact ⟨e,he.trans (le_add_of_nonneg_left hx.1)⟩

theorem square_of_mem {Y : (full s O).K} (hy : Y ∈ admissibleCone s O)
    (i : O.points) (hi : (full s O).weak Y i = 1) : SquareAt Y i := by
  obtain ⟨e,he⟩ := (positive_atom hy i).2 (by rw [hi]; exact zero_lt_one)
  apply square_of_character (χ := e.action) _ e.square
  intro g
  have hr : (full s O).weak (atom e) i = (full s O).weak Y i := by
    rw [weak_atom,Finsupp.single_eq_same,hi]
  exact (character_of_le g he hr).symm.trans (trace_atom e g)

variable {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {ρ : K → G} {r : ℕ} {η : G →* ℂ} [FiniteDimensional ℂ V] [IsNoetherian (Poly V) M]

theorem smaller (S : Indexed s (source C xs)) (hρ : Covers s ρ) (ha : d.Algebraic)
    (hm : power M (input C xs) r = ⊥) (hn : Normal s η)
    {Z : (full s (source C xs)).K} (h : (associated S hρ).value (v ∘ ρ) ≤ Z)
    (τ : PBP) (wp : PPSet) (b : Bool)
    (he : weak s (source C xs) Z = forget (SectionTen.source (τ.cycle wp).realize b))
    (hz : Z ∈ admissibleCone s (source C xs)) :
    (∀ i : (source C xs).points, forget (((S.reduced hn).associated hρ).value (v ∘ ρ)) i ≤ 1) ∧
      ∀ n < r, FibreData xs (d.layer (preserves d xs) n) :=
  predecessor S hρ ha hm hn h τ wp b he (square_of_mem hz)

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
