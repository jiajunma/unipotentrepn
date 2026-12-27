import CombUnipotent.Analysis.IntegralCycleTwistLayers

/-! # The actual compact determinant laws on the associated assignment -/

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

open Characters _root_.ACResult

theorem Indexed.compact_twist (J : Indexed s O) (hη : Normal s η)
    (hc : Covers s ρ) (hd : C.d = 1) (he : C.ε = 1) (p q : ℕ)
    (hw : ((J.reduced hη).associated hc).valid w) :
    let Z := (J.reduced hη).associated hc
    let w' := scale (fun k ↦ character s p q (ρ k)) w
    Z.valid w' ∧ Z.value w' = linearTwist ((-1)^p) ((-1)^q) (Z.value w) := by
  obtain ⟨_,_,u,rfl,d,h⟩ := valid_iff.mp (((J.reduced hη).domain hc _).mp hw)
  exact J.twist_value hη hc hd he p q h hw

open BMSZ.Analysis.SectionTen.InductionStep

theorem Indexed.gradedLaw {S : Stage} {t : PolarOrbit.Cover G S.space}
    {r : S.native.K → G} {P : OrbitRanks S.V xs} (A : Indexed t P)
    (hη : Normal t η) (hc : Covers t r)
    (hr : ∀ k, t.rep (r k) = (S.native.defining.data.rep k).val)
    (hs : OrthogonalSign S) (p q : ℕ) :
    GradedLaw (S := S) ((A.reduced hη).associated hc) p q := by
  have he : S.space.ε = 1 := by
    rw [S.native.matched.eps,BMSZ.Analysis.Polar.Lie.sign]
    rcases hs with h|h <;> simp [BMSZ.Analysis.Polar.Lie.diagonal,h]
  have hu : (fun k ↦ restriction S k p q) = (fun k ↦ character t p q (r k)) := by
    funext k
    change _ = factor S.space (t.rep (r k)) p q
    rw [hr]
    rfl
  intro M _ _ _ _ u h
  rw [hu]
  exact A.compact_twist hη hc (native_sign S hs) he p q h

end BMSZ.Analysis.SectionTen.Moment.Cycle
