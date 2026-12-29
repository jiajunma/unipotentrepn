import CombUnipotent.Howe.VacuumQuotient
import CombUnipotent.Howe.LayerTransport

/-! # The image filtration on the actual Heisenberg quotient -/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable {Z : Model s t α β b} {ρ : (W →ₗ[ℂ] V) →ₗ[ℂ] Module.End ℂ Y} {v : Y}
  {e : Pol ι ≃ₗ[ℂ] vacuumSpace ρ v} (he : Z.VacuumMap ρ v e) (M : HC s X)
  {F : Layers V X} (ha : ∀ u, F.act u = M.D (HC.direction Q u))

namespace VacuumMap

def imageLayers : Layers W (Z.VacuumFull e M) :=
  moveLayers ((Z.presentation M ha).raising Z.onto Z.tgt).layers (he.quotient M)

theorem image_space : (he.imageLayers M ha).space =
    level F ((Z.vacuumClass e M).comp e.toLinearMap) := by
  funext n
  change (level F (Z.q M) n).map (he.quotient M).toLinearMap = _
  rw [level,level,Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext y
  constructor
  · rintro ⟨_,⟨d,m,p,x,h,rfl⟩,rfl⟩
    exact ⟨d,m,p,x,h,rfl⟩
  rintro ⟨d,m,p,x,h,rfl⟩
  exact ⟨_,⟨d,m,p,x,h,rfl⟩,rfl⟩

theorem image_action (u : Coordinate W) :
    (he.imageLayers M ha).act u = he.D M (HC.direction P u) := rfl

def imageTerm {d m : ℕ} (p : Slot ι d) (x : F.space m) :
    (he.imageLayers M ha).space (d/2+m) :=
  ⟨Z.vacuumClass e M (e p.val) x.val,
    ⟨_,slot_mem F (Z.q M) p x le_rfl,he.quotient_apply M p.val x.val⟩⟩

def gradeEquiv :
    ((Z.presentation M ha).raising Z.onto Z.tgt).layers.Gr ≃ₗ[Poly W] (he.imageLayers M ha).Gr :=
  gradedTransport _ (he.quotient M)

theorem gradeEquiv_term {d m : ℕ} (p : Slot ι d) (x : F.space m) :
    let B := (Z.presentation M ha).raising Z.onto Z.tgt
    he.gradeEquiv M ha (B.layers.term (d/2+m) (B.pure p x)) =
      (he.imageLayers M ha).term (d/2+m) (he.imageTerm M ha p x) :=
  gradedTransport_term _ (he.quotient M) _ _

end VacuumMap
end BMSZ.AC.Model
