import CombUnipotent.Analysis.IntegralCycleReduced

/-! # Compact association by thickening reduced orbit readings -/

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
variable {B : Type*} [AddCommGroup B] [PartialOrder B]
namespace Reduced

variable (R : Reduced.{u} s xs B) (hρ : Covers s ρ)
include hρ

theorem additive (e : Seq (S := Poly V) v w t) (hw : Valid s ρ xs w)
    (hI : output C xs ≤ Module.annihilator (Poly V) M) :
    R.read ρ w = R.read ρ v + R.read ρ t := by
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  let _ := Module.compHom L (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) L
  let _ := Module.compHom N (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) N
  obtain ⟨hv,ht⟩ := valid_short hρ e hw
  obtain ⟨hm,_,w',rfl,dw,aw⟩ := valid_iff.mp hw
  obtain ⟨_,_,v',rfl,dv,av⟩ := valid_iff.mp hv
  obtain ⟨_,_,t',rfl,dt,at'⟩ := valid_iff.mp ht
  rw [R.read_eq hρ aw,R.read_eq hρ av,R.read_eq hρ at']
  exact R.add ⟨e.j,e.q,e.inj,e.onto,e.exact,intertwine hρ av aw e.j e.left,
    intertwine hρ aw at' e.q e.right⟩ dv dw dt av aw at' hI

def data : Data.{u} (Poly V) K B (output C xs) where
  good := Valid s ρ xs
  zero := valid_zero s ρ xs
  depth h := h.2.1
  stable := valid_stable
  short := valid_short hρ
  read := R.read ρ
  empty := by
    intro N _ _ _ w
    let _ := Module.compHom N (algebraMap ℂ (Poly V))
    let _ := IsScalarTower.of_compHom ℂ (Poly V) N
    unfold read
    dsimp only
    split
    · exact R.zero _
    rfl
  pos := by
    intro N _ _ v hv hI
    let _ := Module.compHom N (algebraMap ℂ (Poly V))
    let _ := IsScalarTower.of_compHom ℂ (Poly V) N
    obtain ⟨hm,_,u,rfl,d,h⟩ := valid_iff.mp hv
    rw [R.read_eq hρ h]
    exact R.pos d h hI
  add := R.additive hρ

variable [IsOrderedAddMonoid B]

def associated : Associated.{u} (Poly V) K B := (R.data hρ).associated

theorem domain : HasDomain (R.associated hρ) s ρ xs := fun _ ↦ Iff.rfl

theorem thin [Module ℂ M] [IsScalarTower ℂ (Poly V) M] {d : Compatible s u₁}
    (h : d.Algebraic) (hv : (R.associated hρ).valid (u₁ ∘ ρ))
    (hI : output C xs ≤ Module.annihilator (Poly V) M) :
    (R.associated hρ).value (u₁ ∘ ρ) = R.value d :=
  ((R.data hρ).thin hv hI).trans (R.read_eq hρ h)

end Reduced

end BMSZ.Analysis.SectionTen.Moment.Cycle
