import CombUnipotent.Analysis.IntegralCycleReflectionWeak
import CombUnipotent.Analysis.IntegralCycleLineData
import CombUnipotent.Analysis.IntegralTenth
import CombUnipotent.MYD.DescentTotal
import CombUnipotent.MYD.MultiplicityOperators

/-!
# The small predecessor used in the induction in Theorem 10.9

The rank bound follows from the combinatorial multiplicity theorem on the
smaller diagram. We keep the entire bundle class in the comparison, since
recovering a character will also require its restriction to the stabilizer.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
open scoped Classical

theorem MultiplicityFree.weak_le_one {v : MarkedCycle} (hv : MultiplicityFree v)
    (i : SYD.Point) : forget v i ≤ 1 := by
  rw [forget,Finsupp.lmapDomain_apply]
  by_cases h : i ∈ (v.mapDomain forgetPoint).support
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
    rw [Finsupp.mapDomain_apply' _ _ Set.Subset.rfl hv.inj hx,hv.one x hx]
  rw [Finsupp.notMem_support_iff.mp h]
  exact zero_le_one

theorem MultiplicityFree.source {v : MarkedCycle} (hv : MultiplicityFree v) (b : Bool) :
    MultiplicityFree (SectionTen.source v b) := by
  cases b
  · exact hv
  exact hv.twist (Or.inr rfl) (Or.inr rfl)

end BMSZ.Orbit.MYD

namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS _root_.ILS
open scoped Classical Fibres

universe u
variable {G V : Type} {K : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart} {O : OrbitRanks V xs}
  {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {ρ : K → G} {r : ℕ} {Y : (full s O).K}

theorem weak_self (Y : (full s O).K) (i : O.points) :
    weak s O Y i = (full s O).weak Y i :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ _

theorem rank_predecessor (τ : PBP) (wp : PPSet) (b : Bool)
    (he : weak s O Y = forget (SectionTen.source (τ.cycle wp).realize b)) (i : O.points) :
    (full s O).weak Y i ≤ 1 := by
  rw [← weak_self,he]
  exact ((MultiplicityFree.realize (τ.cycle_multiplicity wp)).source b).weak_le_one _

variable [FiniteDimensional ℂ V] [IsNoetherian (Poly V) M] (J : Indexed s O)
  (hρ : Covers s ρ) (ha : d.Algebraic) (hm : power M (output C xs) r = ⊥)

include ha hm

/-- Each single fibre of each layer is an effective summand of the full class. -/
theorem layer_le (i : O.points) {n : ℕ} (hn : n < r) :
    term (d.layer (preserve d xs) n) i ≤ (associated J hρ).value (v ∘ ρ) := by
  let A := (associated J hρ).via ρ
  have hv : A.valid v := valid_iff.mpr ⟨inferInstance,⟨r,hm⟩,v,rfl,d,ha⟩
  have hs := preserve d xs
  change _ ≤ A.value v
  rw [Associated.powers hv hs r hm]
  refine le_trans ?_ (Finset.single_le_sum
    (fun j _ ↦ A.positive (Associated.valid_layer hv hs j)) (Finset.mem_range.mpr hn))
  have : Module.Finite (Poly V) (power M (output C xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  change _ ≤ ((reduced J).associated hρ).value (hs.action n ∘ ρ)
  rw [(reduced J).thin hρ (ha.layer hs n) (Associated.valid_layer hv hs n)
    (layer_killed M (output C xs) n)]
  exact Finset.single_le_sum (fun j _ ↦ term_nonneg (d.layer hs n) j) (Finset.mem_univ i)

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
