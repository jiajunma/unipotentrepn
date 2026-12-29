import CombUnipotent.AC.Rational

/-! # Bounded equivariant modules for both characters of the compact cover -/

noncomputable section
namespace BMSZ.AC.Mixed
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {L M N : Type} [AddCommGroup L] [Module (Poly V) L] [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {u : G → L →+ L} {v : G → M →+ M} {w : G → N →+ N}

/-- The action is already given on the complex group. No extension
or choice of action on a second sheet is part of the input. -/
def Domain (s : Cover G Q) (xs : DualPart) (v : G → M →+ M) : Prop :=
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  IsNoetherian (Poly V) M ∧ (∃ n, power M (output Q xs) n = ⊥) ∧
    ∃ d : Compatible s v, Rational s (compactOp d)

omit [FiniteDimensional ℂ V] in
theorem domain_iff [m : Module ℂ M] [IsScalarTower ℂ (Poly V) M] :
    Domain s xs v ↔ IsNoetherian (Poly V) M ∧ (∃ n, power M (output Q xs) n = ⊥) ∧
      ∃ d : Compatible s v, Rational s (compactOp d) := by
  have h : Module.compHom M (algebraMap ℂ (Poly V)) = m :=
    Module.ext' _ _ (fun c x ↦ IsScalarTower.algebraMap_smul (Poly V) c x)
  subst m
  rfl

omit [FiniteDimensional ℂ V] in
theorem domain_zero [Subsingleton M] (s : Cover G Q) (xs : DualPart)
    (v : G → M →+ M) : Domain s xs v := by
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  have d : Compatible s v := by
    constructor <;> intros <;> exact Subsingleton.elim _ _
  refine domain_iff.mpr ⟨inferInstance,⟨0,Subsingleton.elim _ _⟩,d,fun _ ↦ ?_⟩
  exact ⟨_,_,Regular.Expression.constant (0 : M),Regular.Expression.constant (0 : M),
    fun _ ↦ Subsingleton.elim _ _⟩

theorem domain_stable (h : Domain s xs v) : Stable v (multiple M (output Q xs)) := by
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  obtain ⟨_,_,d,_⟩ := domain_iff.mp h
  have hp := (preserve d xs).powers 1
  rwa [power,pow_one] at hp

omit [FiniteDimensional ℂ V] in
theorem domain_short (e : Seq (S := Poly V) u v w) (h : Domain s xs v) :
    Domain s xs u ∧ Domain s xs w := by
  let _ := Module.compHom L (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) L
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  let _ := Module.compHom N (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) N
  obtain ⟨hn,⟨n,hp⟩,d,hr⟩ := domain_iff.mp h
  have hi := power_iff.mp hp
  exact ⟨domain_iff.mpr ⟨isNoetherian_of_injective e.j e.inj,
      ⟨n,power_iff.mpr (hi.trans (annihilator_inj e.j e.inj))⟩,
      compatible_left d e,rational_left d e hr⟩,
    domain_iff.mpr ⟨isNoetherian_of_surjective e.q (LinearMap.range_eq_top.mpr e.onto),
      ⟨n,power_iff.mpr (hi.trans (annihilator_surj e.q e.onto))⟩,
      compatible_right d e,rational_right d e hr⟩⟩

end BMSZ.AC.Mixed
