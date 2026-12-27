import CombUnipotent.Analysis.IntegralCycleReading

/-! # Typed support of every value of the graded assignment -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

universe u
variable {G K V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {L M N : Type u}
  [AddCommGroup L] [Module (Poly V) L]
  [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {v : K → L →+ L} {w : K → M →+ M} {t : K → N →+ N}
  {u₀ : G → L →+ L} {u₁ : G → M →+ M} {u₂ : G → N →+ N}
  {ρ : K → G} {I : Ideal (Poly V)}
variable [Module ℂ L] [IsScalarTower ℂ (Poly V) L]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {d₀ : Compatible s u₀} {d : Compatible s u₁} {d₂ : Compatible s u₂}
open BMSZ.Orbit.MYD _root_.ILS
variable {η : G →* ℂ} {O : OrbitRanks V xs}

open Graded
variable {k : Kind}

theorem signs_typed {x : Module.End ℂ V} (T : RowTests s x) {E : ILS}
    (hr : Realizes C k) (hx : x ∈ C.p) (he : Fits C x E)
    {Y : Type u} [AddCommGroup Y] [Module ℂ Y] (f : T.rows → Y → Y) :
    signs T E f ∈ markedSpan k := by
  apply Submodule.sum_mem
  intro ε _
  exact (markedSpan k).nsmul_mem (generator_mem (diagram_typed T hr hx he ε)) _

namespace Indexed

variable (J : Indexed s O) (hη : Normal s η) (hc : Covers s ρ)

theorem reduced_typed (hr : Realizes C k) (d : Compatible s u₁) :
    (J.reduced hη).value d ∈ markedSpan k := by
  change ∑ i, J.term η d i ∈ markedSpan k
  exact Submodule.sum_mem _ fun i _ ↦ signs_typed _ hr (J.slice i) (J.fits i) _

theorem typed (hr : Realizes C k) (h : ((J.reduced hη).associated hc).valid w) :
    ((J.reduced hη).associated hc).value w ∈ markedSpan k := by
  obtain ⟨hn,⟨r,hp⟩,u,rfl,d,ha⟩ := valid_iff.mp (((J.reduced hη).domain hc _).mp h)
  have hv : (((J.reduced hη).associated hc).via ρ).valid u := h
  have hs := preserve d xs
  change (((J.reduced hη).associated hc).via ρ).value u ∈ markedSpan k
  rw [Associated.powers hv hs r hp]
  apply Submodule.sum_mem
  intro n _
  have he := (J.reduced hη).thin hc (ha.layer hs n)
    (Associated.valid_layer hv hs n) (layer_killed _ _ _)
  exact he.symm ▸ J.reduced_typed hη hr (d.layer hs n)

end Indexed

end BMSZ.Analysis.SectionTen.Moment.Cycle
