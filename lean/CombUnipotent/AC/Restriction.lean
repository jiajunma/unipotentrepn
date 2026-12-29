import CombUnipotent.Analysis.IntegralPolarUpper
import CombUnipotent.Analysis.IntegralFockDegree

/-! # The open-set assertions in JAMS Lemmas 8.13 and 8.15

For a quasi-coherent module the vanishing of the localized ideal multiple
is tested one element at a time. The multiplier below is allowed to depend on
the element. The assertion includes points outside the orbit closure.
-/

noncomputable section

namespace BMSZ.AC

open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V W M N G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {xs : DualPart}
  [AddCommGroup N] [Module (Poly W) N]

/-- On the complement of the boundary, every stalk of the ideal multiple is zero.
Use the full skew rank locus in the Cartan slice. -/
def Descends (P : ClassicalSpace W) (xs : DualPart)
    (N : Type) [AddCommGroup N] [Module (Poly W) N] : Prop :=
  ∀ x ∈ P.p, (Below x xs → HasColumns x xs) →
    ∀ z ∈ multiple N (output P xs), ∃ d : Poly W, ev x d ≠ 0 ∧ d • z = 0

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
  [Fintype ι] [Algebra (Poly V) (Fock.Pol ι)] [Algebra (Poly W) (Fock.Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Fock.Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Fock.Pol ι → Fock.Pol ι}
  [AddCommGroup M] [Module (Poly V) M] {u : G → M →+ M}

/-- The descent holds for every target-linear quotient of the tensor product.
Taking compact coinvariants is a special case. -/
theorem open_quotient (c : Polarized P Q xs α β)
    (hI : input Q xs ≤ Module.annihilator (Poly V) M)
    (p : TensorProduct (Poly V) (Fock.Pol ι) M →ₗ[Poly W] N)
    (ho : Function.Surjective p) : Descends P xs N := by
  intro x _ hx z hz
  by_cases h : Below x xs
  · obtain ⟨d,hd,hr⟩ := c.reduced_at (hx h)
    obtain ⟨n,hn⟩ := local_power ho hI c.radical hr hz
    exact ⟨d^n,by rw [map_pow]; exact pow_ne_zero _ hd,hn⟩
  have he : ∃ d ∈ output P xs, ev x d ≠ 0 := by
    by_contra! hm
    exact h (below_of_zero hm)
  obtain ⟨d,hd,hx'⟩ := he
  obtain ⟨n,hn⟩ := c.radical (Ideal.mem_map_of_mem _ hd)
  rw [← map_pow] at hn
  exact ⟨d^n,by rw [map_pow]; exact pow_ne_zero _ hx',
    Module.mem_annihilator.mp (killed_on_image ho hI hn) z⟩

theorem lemma_8_15 (c : Polarized P Q xs α β)
    (hI : input Q xs ≤ Module.annihilator (Poly V) M) :
    Descends P xs (Theta (Poly V) (Poly W) a u) :=
  open_quotient c hI _ (diagonal (Poly V) (Poly W) a u).mkQ_surjective

variable [Module ℂ N] [IsScalarTower ℂ (Poly W) N]

omit [FiniteDimensional ℂ W] in
theorem Descends.vanish (h : Descends P xs N) {x : Module.End ℂ W}
    (hp : x ∈ P.p) (hx : HasColumns x xs) (i : ℕ) :
    Subsingleton (Fibre (Layer N (output P xs) (i+1)) x) := by
  let J := output P xs
  let U := power N J (i+1)
  have hj : J ≤ (point x).asIdeal := fun p hv ↦
    RingHom.mem_ker.mpr (hv _ hp (fun j ↦ (hx j).le))
  have ht : Subsingleton (Fibre U x) := by
    have hz (z : Fibre U x) : z = 0 := by
      obtain ⟨v,rfl⟩ := (multiple U (point x).asIdeal).mkQ_surjective z
      have hl : U ≤ multiple N J := by
        unfold U
        rw [power_succ]
        exact Submodule.smul_le.mpr fun _ hc _ _ ↦ Submodule.smul_mem_smul hc Submodule.mem_top
      obtain ⟨d,hd,he⟩ := h x hp (fun _ ↦ hx) _ (hl v.prop)
      have he' := congrArg (multiple U (point x).asIdeal).mkQ
        (show d • v = 0 from Subtype.ext he)
      rw [map_smul,map_zero,scalar_fibre] at he'
      exact (smul_eq_zero.mp he').resolve_left hd
    exact ⟨fun z w ↦ (hz z).trans (hz w).symm⟩
  exact (layerFibre N hj (i+1)).injective.subsingleton

variable [Group H] {t : Cover H P} {v : H → N →+ N}
  {C : Type} [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {E : Associated.{0} (Poly W) H C} {R : OrbitTable.{0,0} t xs C}

/-- The zeroth layer is the reduction modulo the orbit ideal. -/
theorem lemma_8_13 [IsNoetherian (Poly W) N] (e : R.Formula E)
    (d : Compatible (dualCover t) v) (ha : d.Algebraic)
    (hs : Preserves v (output P xs)) {m : ℕ} (hm : power N (output P xs) m = ⊥)
    (h : Descends P xs N) : E.value v = E.value (hs.action 0) := by
  obtain ⟨hv,he⟩ := e.collapse ha hm
    (fun j ↦ h.vanish (R.in_slice j) (R.columns j))
  rw [he,e.layers ha hv hs]
  exact Finset.sum_congr rfl fun j _ ↦ (R.atPoint_first d hs j).symm

end BMSZ.AC
