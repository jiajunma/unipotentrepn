import CombUnipotent.AC.LayerReading
import CombUnipotent.AC.Restriction

/-! # The zeroth ideal layer and the quotient by the orbit ideal -/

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

theorem value_equiv {S H B X Y : Type} [CommRing S] [AddCommGroup B] [PartialOrder B]
    [IsOrderedAddMonoid B] [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
    {v : H → X →+ X} {w : H → Y →+ Y} {E : Associated.{0} S H B}
    (hv : E.valid v) (e : X ≃ₗ[S] Y) (he : ∀ h x, e (v h x) = w h (e x)) :
    E.valid w ∧ E.value v = E.value w := by
  obtain ⟨hw,hl⟩ := Associated.of_surjection hv e.toLinearMap e.surjective he
  have he' (h : H) (y : Y) : e.symm (w h y) = v h (e.symm y) := by
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  exact ⟨hw,le_antisymm (Associated.of_surjection hw e.symm.toLinearMap e.symm.surjective he').2 hl⟩

def zeroth (M : Type) [AddCommGroup M] [Module (Poly V) M] (I : Ideal (Poly V)) :
    Layer M I 0 ≃ₗ[Poly V] M ⧸ multiple M I := by
  let e := LinearEquiv.ofTop (power M I 0) (power_zero M I)
  refine Submodule.Quotient.equiv _ _ e ?_
  unfold multiple
  rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]

omit [FiniteDimensional ℂ V] in
theorem zeroth_apply (M : Type) [AddCommGroup M] [Module (Poly V) M] (I : Ideal (Poly V))
    (z : power M I 0) : zeroth M I ((multiple _ I).mkQ z) = (multiple M I).mkQ z.val := rfl

theorem reduction (hv : (classes s xs).valid v) (hp : Preserves v (output Q xs)) :
    let hs := domain_stable ((domain s xs v).mp hv)
    (classes s xs).valid hs.modulo ∧
    (classes s xs).value (hp.action 0) = (classes s xs).value hs.modulo := by
  apply value_equiv (Associated.valid_layer hv hp 0) (zeroth M _)
  intro g x
  obtain ⟨x,rfl⟩ := (multiple _ _).mkQ_surjective x
  rfl

variable [Module ℂ M] [IsScalarTower ℂ (Poly V) M]

theorem first_fibres (d : Compatible s v) (hp : Preserves v (output Q xs)) :
    reducedClass (d.layer hp 0) xs = reducedClass d xs := by
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  let O := orbitRanks Q xs
  have hi : output Q xs ≤ (point (O.matrix i)).asIdeal :=
    fun _ h ↦ RingHom.mem_ker.mpr
      (h _ (((orbitRanks_placed Q xs).index s).slice i) (fun n ↦ (O.column i i.prop n).le))
  apply Stabilizer.read_equiv _ ((firstFibre M hi).restrictScalars ℂ)
  intro g y
  obtain ⟨z,rfl⟩ := (multiple _ _).mkQ_surjective y
  obtain ⟨x,rfl⟩ := (multiple _ _).mkQ_surjective z
  rfl

end BMSZ.AC.Mixed
