import CombUnipotent.Homogeneous.MarkingImage

/-! # Uniqueness of the marked reading after complexification -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {b : Analysis.Kind}

variable [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (hb : Realizes C b)

open BMSZ.Orbit.MYD _root_.ILS
open scoped TensorProduct

variable {η : G →* ℂ} (J : Indexed s O) (hc : Correction s η)

variable {p q : (Stabilizer.full s O).K × MarkedCycle}
open Stabilizer

include J hb hc

/-- No torsion hypothesis on the ambient Grothendieck group is needed. -/
theorem paired_complex_iff (hp : p ∈ paired s O b η) (hq : q ∈ paired s O b η) :
    (1 : ℂ) ⊗ₜ[ℤ] p.1 = (1 : ℂ) ⊗ₜ[ℤ] q.1 ↔ p.2 = q.2 := by
  refine ⟨fun h ↦ ?_,fun h ↦ congrArg (fun a ↦ (1 : ℂ) ⊗ₜ[ℤ] a) (paired_eq J hb hc hp hq h)⟩
  ext x
  by_cases hx : x ∈ Set.range (encode J hb hc)
  · obtain ⟨e,rfl⟩ := hx
    apply Int.cast_injective (α := ℂ)
    rw [← paired_at J hb hc hp,← paired_at J hb hc hq]
    have he := congrArg (LinearMap.liftBaseChange ℂ (coefficients (s := s) e.1)) h
    rw [LinearMap.liftBaseChange_tmul,one_smul,LinearMap.liftBaseChange_tmul,one_smul] at he
    exact DFunLike.congr_fun he e.2
  rw [paired_support J hb hc hp hx,paired_support J hb hc hq hx]

theorem paired_line (e : Data s O) :
    (atom e.2,Finsupp.single (encode J hb hc e) (1 : ℤ)) ∈ paired s O b η := by
  obtain ⟨E,h,hf,ht,he⟩ := Cycle.Datum.spec hb (J.slice e.1)
    (O.column e.1 e.1.prop).nilpotent hc e.2
  exact AddSubmonoid.subset_closure ⟨e.1,e.2,E,hf,ht,h,
    Prod.ext rfl (congrArg (fun x ↦ Finsupp.single x (1 : ℤ)) he.symm)⟩

theorem paired_exists {a : (full s O).K} (ha : a ∈ admissibleCone s O) :
    ∃ z, (a,z) ∈ paired s O b η := by
  induction ha using AddSubmonoid.closure_induction with
  | mem a h =>
    obtain ⟨i,e,rfl⟩ := h
    exact ⟨_,paired_line hb J hc ⟨i,e⟩⟩
  | zero => exact ⟨0,(paired s O b η).zero_mem⟩
  | add a b _ _ f g =>
    obtain ⟨x,hx⟩ := f
    obtain ⟨y,hy⟩ := g
    exact ⟨x+y,(Stabilizer.paired ..).add_mem hx hy⟩

theorem paired_existsUnique {a : (full s O).K} (ha : a ∈ admissibleCone s O) :
    ∃! z, (a,z) ∈ paired s O b η := by
  obtain ⟨x,hx⟩ := paired_exists hb J hc ha
  exact ⟨x,hx,fun _ hy ↦ paired_unique J hb hc hy hx rfl⟩

end BMSZ.Homogeneous
