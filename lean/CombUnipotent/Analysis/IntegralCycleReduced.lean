import CombUnipotent.Analysis.IntegralCycleDomain

/-! # From equivariant point readings to a compact graded cycle assignment -/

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

def HasDomain (Z : Associated.{u} (Poly V) K B) (s : PolarOrbit.Cover G C)
    (ρ : K → G) (xs : DualPart) : Prop :=
  ∀ {M : Type u} [AddCommGroup M] [Module (Poly V) M] (w : K → M →+ M),
    Z.valid w ↔ Valid s ρ xs w

/-- A reading is needed only on the reduced locus. It is additive on
short exact sequences of modules annihilated by the orbit ideal. -/
structure Reduced (s : PolarOrbit.Cover G C) (xs : DualPart)
    (B : Type*) [AddCommGroup B] [PartialOrder B] where
  value : ∀ {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] {u : G → M →+ M}, Compatible s u → B
  zero : ∀ {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] [Subsingleton M] {u : G → M →+ M}
    (d : Compatible s u), value d = 0
  pos : ∀ {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] [IsNoetherian (Poly V) M] {u : G → M →+ M}
    (d : Compatible s u), d.Algebraic → output C xs ≤ Module.annihilator (Poly V) M → 0 ≤ value d
  add : ∀ {L M N : Type u} [AddCommGroup L] [Module (Poly V) L] [Module ℂ L]
    [IsScalarTower ℂ (Poly V) L] [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] [AddCommGroup N] [Module (Poly V) N] [Module ℂ N]
    [IsScalarTower ℂ (Poly V) N] [IsNoetherian (Poly V) M] {v : G → L →+ L}
    {w : G → M →+ M} {t : G → N →+ N} (_e : Seq (S := Poly V) v w t)
    (dv : Compatible s v) (dw : Compatible s w) (dt : Compatible s t),
    dv.Algebraic → dw.Algebraic → dt.Algebraic →
    output C xs ≤ Module.annihilator (Poly V) M → value dw = value dv + value dt

namespace Reduced

variable (R : Reduced.{u} s xs B) (hρ : Covers s ρ)

def read (ρ : K → G) (w : K → M →+ M) : B :=
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  if h : Extends s ρ w then R.value h.choose_spec.2.choose else 0

include hρ in
theorem read_eq [m : Module ℂ M] [IsScalarTower ℂ (Poly V) M]
    {d : Compatible s u₁} (h : d.Algebraic) : R.read ρ (u₁ ∘ ρ) = R.value d := by
  have he : Module.compHom M (algebraMap ℂ (Poly V)) = m :=
    Module.ext' _ _ (fun c x ↦ IsScalarTower.algebraMap_smul (Poly V) c x)
  subst m
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  have hh : Extends s ρ (u₁ ∘ ρ) := ⟨u₁,rfl,d,h⟩
  unfold read
  dsimp only
  rw [dite_eq_left hh]
  have hu : hh.choose = u₁ := by
    have hi := intertwine hρ hh.choose_spec.2.choose_spec h
      (LinearMap.id : M →ₗ[Poly V] M)
      (fun k x ↦ DFunLike.congr_fun (congrFun hh.choose_spec.1 k) x)
    exact funext fun g ↦ AddMonoidHom.ext (hi g)
  have key {u v : G → M →+ M} (e : u = v) (f : Compatible s u)
      (g : Compatible s v) : R.value f = R.value g := by subst v; rfl
  exact key hu _ _

end Reduced

end BMSZ.Analysis.SectionTen.Moment.Cycle
