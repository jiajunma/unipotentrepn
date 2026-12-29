import CombUnipotent.AC.Regular
import CombUnipotent.AC.Restriction

/-! # Closure ideals on the open set in JAMS 8.8, 8.13 and 8.15

The regular power bound and the descent assertion use only the two
polarized polynomial maps. No action on a Fock module or assumption
about finite length enters either assertion.
-/

noncomputable section
namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V W G H ι M N : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {xs : DualPart} [AddCommGroup N] [Module (Poly W) N]

/-- Vanishing of the ideal multiple, stalk by stalk, on the complement
of the boundary of the actual full orbit in the Cartan slice. -/
def DescendsOnOpen (P : ClassicalSpace W) (xs : DualPart)
    (N : Type) [AddCommGroup N] [Module (Poly W) N] : Prop :=
  ∀ x ∈ P.p, x ∈ away P xs →
    ∀ z ∈ multiple N (sliceIdeal P xs), ∃ d : Poly W, ev x d ≠ 0 ∧ d • z = 0

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]

/-- Coordinates exist on the entire actual polarization, including the
zero space. The two algebras use the actual pullbacks in opposite orders. -/
theorem polarized_coordinates (hd : P.IsHoweDual Q)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hx : (shape P xs).Nonempty) :
    ∃ (k : ℕ) (α : (Fin k → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W))
      (β : (Fin k → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)),
      letI := (pullback α β).toAlgebra
      letI := (pullback β α).toAlgebra
      Polarized P Q xs α β := by
  let U := P.polarization Q
  let f := (Module.finBasis ℂ U).equivFun.symm
  let β := U.subtype.comp f.toLinearMap
  let α := (P.bilAdjoint Q).comp β
  let _ := (pullback α β).toAlgebra
  let _ := (pullback β α).toAlgebra
  refine ⟨finrank ℂ U, α, β, hd, ?_, ?_, fun _ ↦ rfl, h, hx.choose_spec.2.size, rfl, rfl⟩
  · unfold β
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr f.surjective,
      Submodule.map_top,Submodule.range_subtype]
  · exact LinearMap.ker_eq_bot.mpr (U.subtype_injective.comp f.injective)

theorem away_iff (hx : (shape P xs).Nonempty) {x : Module.End ℂ W} (hp : x ∈ P.p) :
    x ∈ away P xs ↔ (Below x xs → HasColumns x xs) := by
  rw [away, closure_eq hx]
  constructor
  · intro h hr
    by_contra hn
    exact h ⟨⟨hp.1,hr⟩,fun he ↦ hn he.2⟩
  · exact fun h he ↦ he.2 ⟨hp.1,h he.1.2⟩

theorem descends_iff (hx : (shape P xs).Nonempty) :
    DescendsOnOpen P xs N ↔ Descends P xs N := by
  rw [DescendsOnOpen, slice_rank hx]
  exact ⟨fun h x hp hm ↦ h x hp ((away_iff hx hp).mpr hm),
    fun h x hp hm ↦ h x hp ((away_iff hx hp).mp hm)⟩

section
variable [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} [AddCommGroup M] [Module (Poly V) M] {u : G → M →+ M}

omit [SMulCommClass (Poly V) (Poly W) (Pol ι)] in
/-- The same exponent works for every source and every target-linear
quotient of the pulled-back source. -/
theorem slice_transport (c : Polarized P Q xs α β) (hx : (shape P xs).Nonempty) :
    ∃ l, Transport (Pol ι) (sliceIdeal Q (DualPart.momentDescent xs (finrank ℂ V)))
      (sliceIdeal P xs) l := by
  rw [slice_rank hx, slice_rank (descent_nonempty c.dual c.regular hx)]
  exact Transport.of_radical c.radical (Ideal.fg_of_isNoetherianRing _)

/-- JAMS 8.8 concerns the commutative lift. -/
theorem commutative_8_8 (c : Polarized P Q xs α β) (hx : (shape P xs).Nonempty)
    (h : ∃ m, power M (sliceIdeal Q (DualPart.momentDescent xs (finrank ℂ V))) m = ⊥) :
    ∃ n, power (Theta (Poly V) (Poly W) a u) (sliceIdeal P xs) n = ⊥ := by
  obtain ⟨l,hl⟩ := slice_transport c hx
  obtain ⟨m,hm⟩ := h
  exact ⟨l*m,Image.bounded _ hl (diagonal (Poly V) (Poly W) a u).mkQ_surjective hm⟩

/-- JAMS 8.15 with the two closure ideals. No finite generation is needed. -/
theorem descends_8_15 (c : Polarized P Q xs α β) (hx : (shape P xs).Nonempty)
    (h : sliceIdeal Q (DualPart.momentDescent xs (finrank ℂ V)) ≤
      Module.annihilator (Poly V) M) :
    DescendsOnOpen P xs (Theta (Poly V) (Poly W) a u) := by
  rw [slice_rank (descent_nonempty c.dual c.regular hx)] at h
  exact (descends_iff hx).mpr (lemma_8_15 c h)

end

variable [Group H] [Module ℂ N] [IsScalarTower ℂ (Poly W) N]
  {t : Cover H P} {v : H → N →+ N}
  {C : Type} [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {E : Associated.{0} (Poly W) H C} {R : OrbitTable.{0,0} t xs C}

/-- JAMS 8.13 for a reading by the given stabilizer table. -/
theorem restrict_8_13 [IsNoetherian (Poly W) N] (hx : (shape P xs).Nonempty)
    (e : R.Formula E) (d : Compatible (dualCover t) v) (ha : d.Algebraic)
    (hs : Preserves v (sliceIdeal P xs)) {m : ℕ} (hm : power N (sliceIdeal P xs) m = ⊥)
    (h : DescendsOnOpen P xs N) : E.value v = E.value (hs.action 0) := by
  revert hs
  rw [slice_rank hx] at hm ⊢
  exact fun h' ↦ lemma_8_13 e d ha h' hm ((descends_iff hx).mp h)

end BMSZ.AC
