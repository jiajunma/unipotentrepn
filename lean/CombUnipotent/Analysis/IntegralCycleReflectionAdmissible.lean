import CombUnipotent.Analysis.IntegralCycleReflectionSource
import CombUnipotent.Analysis.IntegralCycleReflectionTrace
import CombUnipotent.Analysis.IntegralLeviSquare

/-!
# Admissible source fibres without invoking Theorem 5.3

It suffices to know an upper bound by a class of rank at most one on
each orbit and the differential of its character squared where the rank
is one. The comparison can therefore be used before proving equality in
Theorem 10.2, including on an intermediate source of the second lift.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open scoped Classical Fibres

universe u
variable {G V : Type} {K : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart} {O : OrbitRanks V xs}
  {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {ρ : K → G} {r : ℕ} {Y : (full s O).K} {i : O.points} {χ : G → ℂ}

def traceAt (Y : (full s O).K) (i : O.points) (g : groupAt s O i) : ℂ :=
  character (groupAt s O) (coordinates s) i g Y

/-- Definition 4.2 expressed on the character of a rank-one class. -/
def SquareAt (Y : (full s O).K) (i : O.points) :=
  ∀ p ∈ central C (O.matrix i), ∀ k, ∀ h : Curve s (O.matrix i) p k,
    HasDerivAt (fun z ↦ traceAt Y i ⟨k z,s.compact _,h.central z⟩ ^ 2)
      (tr (ad p) (central C (O.matrix i))) 0

theorem square_of_character (he : ∀ g : groupAt s O i, traceAt Y i g = χ g.val)
    (h : SquareCondition s (O.matrix i) χ) : SquareAt Y i := by
  intro p hp k hk
  simp only [he]
  exact h p hp k hk

theorem traceAt_of_line [Module.Finite (Poly V) M] (ha : d.Algebraic)
    (L : Line d (O.matrix i) χ) (g : groupAt s O i) :
    traceAt (term d i) i g = χ g.val := by
  have := finite_fibre M (O.matrix i)
  have h : representation d i g = χ g.val • LinearMap.id :=
    LinearMap.ext (L.scalar _ (fixed i g))
  rw [traceAt,term_eq ha i,character_ofAction,h,map_smul,LinearMap.trace_id,
    L.trivialization.finrank_eq,finrank_self,Nat.cast_one,smul_eq_mul,mul_one]

/-- The upper class only needs the square condition at the chosen orbit.
No condition is imposed where its rank vanishes. -/
theorem admissible_of_le [Module.Finite (Poly V) M] (ha : d.Algebraic)
    (h : term d i ≤ Y) (hw : (full s O).weak Y i ≤ 1)
    (hs : (full s O).weak Y i = 1 → SquareAt Y i) :
    FibreAdmissible d (O.matrix i) := by
  have hb : (full s O).Below (term d i) Y := h
  have hr := hb.weak_le i
  rw [weak_term ha,Finsupp.single_eq_same] at hr
  rcases line_of_small d (hr.trans hw) with hz|⟨χ,⟨L⟩⟩
  · exact subsingleton_admissible d
  rw [L.trivialization.finrank_eq,finrank_self,Nat.cast_one] at hr
  have hy := le_antisymm hw hr
  have he : (full s O).weak (term d i) i = (full s O).weak Y i := by
    rw [weak_term ha,Finsupp.single_eq_same,L.trivialization.finrank_eq,
      finrank_self,Nat.cast_one,hy]
  apply (fibre_iff L).mpr
  intro p hp k hk
  have ht := hs hy p hp k hk
  have hχ (g : groupAt s O i) : traceAt Y i g = χ g.val :=
    (character_of_le g h he).symm.trans (traceAt_of_line ha L g)
  simp only [hχ] at ht
  exact ht

variable [FiniteDimensional ℂ V] [IsNoetherian (Poly V) M] (J : Indexed s O)
  (hρ : Covers s ρ) (ha : d.Algebraic) (hm : power M (output C xs) r = ⊥)
  {η : G →* ℂ}

include ha hm in
theorem layers_of_le (hn : Normal s η) (h : (associated J hρ).value (v ∘ ρ) ≤ Y)
    (hw : ∀ i : O.points, (full s O).weak Y i ≤ 1)
    (hs : ∀ i : O.points, (full s O).weak Y i = 1 → SquareAt Y i) :
    (∀ i : O.points, forget (((J.reduced hn).associated hρ).value (v ∘ ρ)) i ≤ 1) ∧
      ∀ n < r, ∀ i : O.points, FibreAdmissible (d.layer (preserve d xs) n) (O.matrix i) := by
  constructor
  · intro i
    have hv : Valid s ρ xs (v ∘ ρ) := valid_iff.mpr ⟨inferInstance,⟨r,hm⟩,v,rfl,d,ha⟩
    rw [← weak_marked J hρ hn hv,weak_self]
    exact ((Fibres.Below.weak_le h) i).trans (hw i)
  intro n hnr i
  have : Module.Finite (Poly V) (power M (output C xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact admissible_of_le (ha.layer (preserve d xs) n)
    ((layer_le J hρ ha hm i hnr).trans h) (hw i) (hs i)

/-- The two hypotheses on the source in the ordinary and quaternionic
versions of the upper bound, specialized to the smaller painted diagram. -/
theorem predecessor (S : Indexed s (source C xs)) (hρ : Covers s ρ) (ha : d.Algebraic)
    (hm : power M (input C xs) r = ⊥) (hn : Normal s η)
    {Z : (full s (source C xs)).K} (h : (associated S hρ).value (v ∘ ρ) ≤ Z)
    (τ : PBP) (wp : PPSet) (b : Bool)
    (he : weak s (source C xs) Z = forget (SectionTen.source (τ.cycle wp).realize b))
    (hs : ∀ i : (source C xs).points,
      (full s (source C xs)).weak Z i = 1 → SquareAt Z i) :
    (∀ i : (source C xs).points, forget (((S.reduced hn).associated hρ).value (v ∘ ρ)) i ≤ 1) ∧
      ∀ n < r, FibreData xs (d.layer (preserves d xs) n) :=
  layers_of_le S hρ ha hm hn h (rank_predecessor τ wp b he) hs

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
