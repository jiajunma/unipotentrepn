import CombUnipotent.Homogeneous.MatrixClassification
import CombUnipotent.Homogeneous.LineIndependence

/-! # The unique line entry of an admissible orbit fibre -/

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

omit [FiniteDimensional ℂ V] in
theorem scalar_entry (A : Stabilizer.Entry (Stabilizer.groupAt s O) (Stabilizer.coordinates s))
    (e : Cycle.Datum s (O.matrix A.base)) (hn : finrank ℂ A.space = 1)
    (h : ∀ g v, A.action g v = e.action g.val • v) :
    A = Stabilizer.entry (Stabilizer.line_regular e) := by
  rcases A with ⟨i,m,ρ,hρ⟩
  change finrank ℂ (Fin m → ℂ) = 1 at hn
  have he : m = finrank ℂ ℂ := by
    rw [finrank_pi,Fintype.card_fin] at hn
    rw [hn,finrank_self]
  subst m
  have h₁ : ρ = (Stabilizer.entry (Stabilizer.line_regular e)).action := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro v
    refine (h g v).trans ?_
    change e.action g.val • v = Stabilizer.coords ℂ
      (e.action g.val • (Stabilizer.coords ℂ).symm v)
    rw [map_smul,LinearEquiv.apply_symm_apply]
  have heq {a b : Stabilizer.groupAt s O i →* Module.End ℂ (Fin (finrank ℂ ℂ) → ℂ)}
      (ha : Stabilizer.Polynomial (Stabilizer.groupAt s O) (Stabilizer.coordinates s) a)
      (hb : Stabilizer.Polynomial (Stabilizer.groupAt s O) (Stabilizer.coordinates s) b)
      (he : a = b) : Stabilizer.Entry.mk i _ a ha = Stabilizer.Entry.mk i _ b hb := by
    subst b
    rfl
  exact heq hρ (Stabilizer.entry (Stabilizer.line_regular e)).regular h₁

include hs hb in
theorem admissible_entry_line
    (A : Stabilizer.Entry (Stabilizer.groupAt s O) (Stabilizer.coordinates s))
    (hx : O.matrix A.base ∈ C.p) (ha : AdmissibleEntry s O A) :
    ∃ e : Cycle.Datum s (O.matrix A.base), A = Stabilizer.entry (Stabilizer.line_regular e) := by
  have hn := (O.column A.base A.base.prop).nilpotent
  have hρ : AdmissibleFibre s O A.base A.action := ha
  obtain ⟨e,he,-⟩ := admissible_line hs A.regular hρ hb hx hn
  exact ⟨e,scalar_entry A e (admissible_dimension hs A.regular hρ hb hx hn) he⟩

end BMSZ.Homogeneous
