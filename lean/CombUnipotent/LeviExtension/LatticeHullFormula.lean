import CombUnipotent.LeviExtension.LatticeHullExtend
import CombUnipotent.LeviExtension.LatticeHullTransfer
import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.LatticeParameterModule
import Mathlib.RingTheory.Finiteness.Basic

/-! # A finite A-span of finitely generated orbit spans gives the required lattice hull -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A M G : Type} [CommRing A] [AddCommGroup M]
    [Module ℂ M] [Module A M] [Group G]
    {S : Set M} {P : Submodule A M}
    {D : G → End ℂ M}

/-- A finite A-span of finitely generated orbit spans gives the required lattice hull. -/
theorem lattice_hull_formula {t : A}
    (hC : ∀ c : ℂ, ∃ a : A, ∀ x : M, c • x = a • x)
    (hf : ∀ x : M, FiniteDimensional ℂ ↥(Submodule.span ℂ (Set.range fun g : G ↦ D g x)))
    (hD : ∀ g : G, ∀ a : A, ∃ b : A, ∀ x : M, D g (a • x) = b • D g x)
    (h₁ : ∀ x : M, D 1 x = x)
    (hm : ∀ g h : G, ∀ x : M, D g (D h x) = D (h * g) x)
    (hp : Module.Finite A ↥P)
    (hl : IsLocalizedModule (Submonoid.powers t) P.subtype) :
    ∃ L : Submodule A M, P ≤ L ∧ Module.Finite A ↥L ∧
      IsLocalizedModule (Submonoid.powers t) L.subtype ∧
      ∀ g : G, ∀ x ∈ L, D g x ∈ L := by
  classical
  let V : M → Submodule ℂ M := fun x ↦
    Submodule.span ℂ (Set.range fun g : G ↦ D g x)
  have hCA : ∀ (E : Set M) (y : M), y ∈ Submodule.span ℂ E →
      y ∈ Submodule.span A E := by
    intro E y hy
    refine Submodule.span_induction
      (motive := fun z _ ↦ z ∈ Submodule.span A E) ?_ ?_ ?_ ?_ hy
    · intro z hz
      exact Submodule.subset_span hz
    · exact (Submodule.span A E).zero_mem
    · intro z w hz hw ihz ihw
      exact (Submodule.span A E).add_mem ihz ihw
    · intro c z hz ihz
      obtain ⟨a, ha⟩ := hC c
      rw [ha z]
      exact (Submodule.span A E).smul_mem a ihz
  have hVstable (g : G) (x y : M) (hy : y ∈ V x) : D g y ∈ V x := by
    change y ∈ Submodule.span ℂ (Set.range fun k : G ↦ D k x) at hy
    refine Submodule.span_induction
      (motive := fun z _ ↦ D g z ∈ V x) ?_ ?_ ?_ ?_ hy
    · intro z hz
      obtain ⟨h, rfl⟩ := hz
      rw [hm g h x]
      apply Submodule.subset_span
      exact ⟨h * g, rfl⟩
    · rw [map_zero]
      exact (V x).zero_mem
    · intro z w hz hw ihz ihw
      rw [map_add]
      exact (V x).add_mem ihz ihw
    · intro c z hz ihz
      rw [map_smul]
      exact (V x).smul_mem c ihz
  have hPfg : P.FG := by
    have hPtop : (⊤ : Submodule A ↥P).FG := Module.finite_def.mp hp
    simpa only [Submodule.fg_top] using hPtop
  obtain ⟨T₀, hT₀fin, hTspan⟩ := Submodule.fg_def.mp hPfg
  have hVfg (x : M) : (V x).FG := by
    letI : FiniteDimensional ℂ ↥(V x) := hf x
    have htop : (⊤ : Submodule ℂ ↥(V x)).FG :=
      Module.finite_def.mp (inferInstance : Module.Finite ℂ ↥(V x))
    simpa only [Submodule.fg_top] using htop
  have hFex : ∀ x : M, ∃ F : Set M, F.Finite ∧ Submodule.span ℂ F = V x := by
    intro x
    exact Submodule.fg_def.mp (hVfg x)
  choose F hF using hFex
  have hFfin (x : M) : (F x).Finite := (hF x).1
  have hFspan (x : M) : Submodule.span ℂ (F x) = V x := (hF x).2
  let U : Set M := ⋃ x ∈ T₀, F x
  have hU_of {x z : M} (hx : x ∈ T₀) (hz : z ∈ F x) : z ∈ U := by
    change z ∈ ⋃ x ∈ T₀, F x
    simp only [Set.mem_iUnion]
    exact ⟨x, hx, hz⟩
  have hUdest {z : M} (hz : z ∈ U) : ∃ x, x ∈ T₀ ∧ z ∈ F x := by
    change z ∈ ⋃ x ∈ T₀, F x at hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hxT, hzF⟩ := hz
    exact ⟨x, hxT, hzF⟩
  have hUfin : U.Finite := by
    change (⋃ x ∈ T₀, F x).Finite
    exact hT₀fin.biUnion (fun x _ ↦ hFfin x)
  let L : Submodule A M := Submodule.span A U
  have hFsubU {x : M} (hx : x ∈ T₀) : F x ⊆ U := by
    intro z hz
    exact hU_of hx hz
  have hspanFU (x : M) (hx : x ∈ T₀) :
      Submodule.span A (F x) ≤ L := by
    apply Submodule.span_le.mpr
    intro z hz
    exact Submodule.subset_span (hFsubU hx hz)
  have hPL : P ≤ L := by
    rw [← hTspan]
    apply Submodule.span_le.mpr
    intro x hx
    have hxO : x ∈ Set.range (fun g : G ↦ D g x) := ⟨1, h₁ x⟩
    have hxV : x ∈ V x := Submodule.subset_span hxO
    have hxspanC : x ∈ Submodule.span ℂ (F x) := by
      rw [hFspan x]
      exact hxV
    have hxspanA := hCA (F x) x hxspanC
    exact (hspanFU x hx) hxspanA
  have hstab : ∀ g : G, ∀ x ∈ L, D g x ∈ L := by
    intro g x hx
    change x ∈ Submodule.span A U at hx
    refine Submodule.span_induction
      (motive := fun z _ ↦ D g z ∈ L) ?_ ?_ ?_ ?_ hx
    · intro z hz
      obtain ⟨x, hxT, hzF⟩ := hUdest hz
      have hzV : z ∈ V x := by
        rw [← hFspan x]
        exact Submodule.subset_span hzF
      have hdspanC : D g z ∈ Submodule.span ℂ (F x) := by
        rw [hFspan x]
        exact hVstable g x z hzV
      have hdspanA := hCA (F x) (D g z) hdspanC
      exact (hspanFU x hxT) hdspanA
    · rw [map_zero]
      exact L.zero_mem
    · intro z w hz hw ihz ihw
      rw [map_add]
      exact L.add_mem ihz ihw
    · intro a z hz ihz
      obtain ⟨b, hb⟩ := hD g a
      rw [hb z]
      exact L.smul_mem b ihz
  have hLfg : L.FG := by
    apply Submodule.fg_def.mpr
    exact ⟨U, hUfin, rfl⟩
  have hLtop : (⊤ : Submodule A ↥L).FG := by
    simpa only [Submodule.fg_top] using hLfg
  have hLfin : Module.Finite A ↥L := Module.finite_def.mpr hLtop
  have hLloc : IsLocalizedModule (Submonoid.powers t) L.subtype :=
    lattice_hull_transfer hl hPL
  exact ⟨L, hPL, hLfin, hLloc, hstab⟩

end BMSZ.Theory.LeviExtension.Effective
