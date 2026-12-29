import CombUnipotent.Howe.SheetAction
import CombUnipotent.Analysis.IntegralCompactUntwist
import CombUnipotent.Analysis.ThetaSaturation

/-!
# Polynomial continuation on a single compact orbit

It suffices that the orbit map of one vector factors through the
matrix projection. Its full cyclic span then has the same property.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.Moment
open OrbitFibre OrbitFibre.Regular PolynomialImage
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G K X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q} {ρ : K →* G}

open MeasureTheory HarishChandra

variable (r : K →* Module.End ℂ X)

theorem orbit_factors (x : X)
    (h : ∀ k l, s.rep (ρ k) = s.rep (ρ l) → r k x = r l x)
    (k l) (he : s.rep (ρ k) = s.rep (ρ l)) :
    ∀ y ∈ orbit r x, r k y = r l y := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨a,rfl⟩ := hm
    have e := h (k*a) (l*a) (by rw [map_mul,map_mul,map_mul,map_mul,he])
    rw [map_mul,map_mul] at e
    exact e
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul _ _ _ ha => rw [map_smul,map_smul,ha]

variable [FiniteDimensional ℂ V] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  (c : RealMatrix s ρ) (hr : weakContinuous r) (hf : ∀ x, FiniteDimensional ℂ (orbit r x))

include dk c hr hf

theorem orbit_continues (x : X)
    (h : ∀ k l, s.rep (ρ k) = s.rep (ρ l) → r k x = r l x) :
    Extends s ρ (fun k ↦ r k x) := by
  let T := orbit r x
  have : FiniteDimensional ℂ T := hf x
  let u := restrictAction r T (orbit_stable r x)
  have hc : weakContinuous u := by
    intro y L
    obtain ⟨D,hD⟩ := L.exists_extend (p := T)
    rw [← hD]
    exact hr y.val D
  have he : ∀ k l, s.rep (ρ k) = s.rep (ρ l) → ∀ y, u k y = u l y :=
    fun k l hkl y ↦ Subtype.ext (orbit_factors r x h k l hkl _ y.prop)
  exact (PolynomialImage.vector dk c u hc he ⟨x,self_mem_orbit r x⟩).post T.subtype

theorem twisted_continues (x : X)
    (h : ∀ k l, s.rep (ρ k) = s.rep (ρ l) →
      s.vacuum (ρ k) • r k x = s.vacuum (ρ l) • r l x) :
    Extends s ρ (fun k ↦ s.vacuum (ρ k) • r k x) := by
  let t := scaled (s.vacuum.comp ρ) r
  have ht : weakContinuous t := by
    intro y L
    simp only [t,scaled_apply,MonoidHom.comp_apply,map_smul,smul_eq_mul]
    exact c.vacuum.mul (hr y L)
  have ft (y) : FiniteDimensional ℂ (orbit t y) := by
    have := hf y
    apply Submodule.finiteDimensional_of_le (S₂ := orbit r y)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.smul_mem _ _ (mem_orbit r k y)
  exact orbit_continues t dk c ht ft x h

end BMSZ.AC
