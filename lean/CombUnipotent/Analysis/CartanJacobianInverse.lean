import CombUnipotent.Analysis.CartanJacobianFactors
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Recovering inverse chart derivatives from forward regularity

The inverse to the KAK parametrization is only required to be continuous
on the regular target. A linear left inverse to the forward differential
suffices to differentiate the inverse on all incoming sets, including
the exceptional set.
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open Matrix Set RootDensity MeasureTheory Filter
open scoped Topology Classical

variable {G E B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]

/-- A topological angular section on the regular set and a separate
parametrization of the missing points, with no inverse differentiability. -/
structure Section (G E : Type*) [TopologicalSpace G] [MeasurableSpace G]
    [TopologicalSpace E] [MeasurableSpace E] where
  D : Set E
  F : E → G
  back : G → E
  src : IsOpen D
  tgt : IsOpen (F '' D)
  read : LeftInvOn back F D
  meas : Measurable F
  cont : ContinuousOn F D
  inv : ContinuousOn back (F '' D)
  N : Set E
  Z : E → G
  boundary : ContinuousOn Z N

namespace Section
variable (S : Section G E)

def inverse := (S.F '' S.D).piecewise S.back (fun _ ↦ 0)

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [BorelSpace E] [NormedSpace ℝ E] in
theorem inv_read : LeftInvOn S.inverse S.F S.D := by
  intro x hx
  rw [inverse,piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ hx),S.read hx]

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [BorelSpace E] [NormedSpace ℝ E] in
theorem inv_cont : ContinuousOn S.inverse (S.F '' S.D) := by
  apply S.inv.congr
  exact fun _ hy ↦ piecewise_eq_of_mem _ _ _ hy

omit [BorelSpace G] [BorelSpace E] in
theorem transition (ρ : G →* B)
    (hd : ∀ x ∈ S.D, DifferentiableAt ℝ (ρ ∘ S.F) x)
    (hi : ∀ x ∈ S.D, Function.Injective (fderiv ℝ (ρ ∘ S.F) x))
    (Y : E → G) (W : Set E) (hy : ContinuousOn Y W)
    (hm : DifferentiableOn ℝ (ρ ∘ Y) W) (g : G) :
    DifferentiableOn ℝ (change Y S.inverse g) (W ∩ (fun x ↦ g * Y x) ⁻¹' (S.F '' S.D)) := by
  let V := W ∩ (fun x ↦ g * Y x) ⁻¹' (S.F '' S.D)
  let T := change Y S.inverse g
  have hT (x) (hx : x ∈ V) : T x ∈ S.D ∧ S.F (T x) = g * Y x := by
    obtain ⟨y,hy',he⟩ := hx.2
    change S.inverse (g * Y x) ∈ S.D ∧ S.F (S.inverse (g * Y x)) = g * Y x
    change S.F y = g * Y x at he
    rw [← he,S.inv_read hy']
    exact ⟨hy',rfl⟩
  intro x hx
  have ht : ContinuousWithinAt T V x :=
    (S.inv_cont (g * Y x) hx.2).comp (f := fun z ↦ g * Y z) (s := V)
      (((hy x hx.1).mono inter_subset_left).const_mul g) (fun _ h ↦ h.2)
  have hs : Tendsto T (𝓝[V] x) (𝓝[S.D] T x) :=
    ht.tendsto_nhdsWithin fun y hy' ↦ (hT y hy').1
  let L := fderiv ℝ (ρ ∘ S.F) (T x)
  obtain ⟨A,hA⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hi _ (hT x hx).1))
  have ha : Function.LeftInverse (LinearMap.toContinuousLinearMap A) L :=
    fun v ↦ DFunLike.congr_fun hA v
  let U := fun z ↦ ρ g * (ρ ∘ Y) z
  have hc : (ρ ∘ S.F) ∘ T =ᶠ[𝓝[V] x] U := by
    filter_upwards [self_mem_nhdsWithin] with y hy'
    simp only [U,Function.comp_apply,(hT y hy').2,map_mul]
  have hh : DifferentiableWithinAt ℝ U V x :=
    (((hm x hx.1).mono inter_subset_left).hasFDerivWithinAt.const_mul (ρ g)).differentiableWithinAt
  exact (HasFDerivWithinAt.of_comp_of_leftInverse hs
    (hd _ (hT x hx).1).hasFDerivAt.hasFDerivWithinAt hh.hasFDerivWithinAt hc ha hx).differentiableWithinAt

def chart (ρ : G →* B) (hd : ∀ x ∈ S.D, DifferentiableAt ℝ (ρ ∘ S.F) x)
    (hi : ∀ x ∈ S.D, Function.Injective (fderiv ℝ (ρ ∘ S.F) x))
    (hz : DifferentiableOn ℝ (ρ ∘ S.Z) S.N) : Chart G E where
  D := S.D
  F := S.F
  B := S.inverse
  domain := S.src.measurableSet
  forward := S.meas
  backward := S.inv.measurable_piecewise continuousOn_const S.tgt.measurableSet
  read := S.inv_read
  exceptional := S.N
  Z := S.Z
  regular := S.transition ρ hd hi S.Z S.N S.boundary hz
  deriv g := fderivWithin ℝ (change S.F S.inverse g) (overlap S.F S.D g)
  smooth g x hx := (S.transition ρ hd hi S.F S.D S.cont
    (fun y hy ↦ (hd y hy).differentiableWithinAt) g x hx).hasFDerivWithinAt

omit [BorelSpace G] [BorelSpace E] in
theorem unique (g : G) : UniqueDiffOn ℝ (overlap S.F S.D g) :=
  ((S.cont.const_mul g).isOpen_inter_preimage S.src S.tgt).uniqueDiffOn

end Section
end BMSZ.Analysis.Polar
