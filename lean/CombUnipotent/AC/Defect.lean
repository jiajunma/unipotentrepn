import CombUnipotent.Analysis.IntegralPolarUpper
import CombUnipotent.Analysis.IntegralFockDegree

/-! # What the two inequalities in JAMS 8.16 and 8.17 lose

The first family of kernels comes from the image filtration on commutative
theta. The last kernel comes from passing to the graded quotient. Keep them
as actual equivariant modules, so equality has an orbitwise test.
-/

noncomputable section

namespace BMSZ.AC

open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit

universe u
variable {S H C : Type} [CommRing S] [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {L N : Type u} [AddCommGroup L] [Module S L] [AddCommGroup N] [Module S N]
  {v : H → L →+ L} {τ : H → N →+ N}

def onKernel (f : L →ₗ[S] N) (he : ∀ g x, f (v g x) = τ g (f x)) : H → f.ker →+ f.ker :=
  Stable.restrict (t := v) (T := f.ker) (by
    intro g x hx
    exact LinearMap.mem_ker.mpr (by rw [he,LinearMap.mem_ker.mp hx,map_zero]))

omit [IsOrderedAddMonoid C] in
theorem exact_value (E : Associated.{u} S H C) (hv : E.valid v)
    (f : L →ₗ[S] N) (hf : Function.Surjective f) (he : ∀ g x, f (v g x) = τ g (f x)) :
    E.valid τ ∧ 0 ≤ E.value (onKernel f he) ∧
    E.value v = E.value τ + E.value (onKernel f he) := by
  obtain ⟨hk,ht,h⟩ := E.short (v := onKernel f he) f.ker.subtype f Subtype.val_injective
    hf (Submodule.range_subtype _) (fun _ _ ↦ rfl) he hv
  exact ⟨ht,E.positive hk,h.trans (add_comm _ _)⟩

variable {V W M G ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [Fintype ι] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Fock.Pol ι)] [Algebra (Poly W) (Fock.Pol ι)]
  [IsScalarTower ℂ (Poly V) (Fock.Pol ι)] [IsScalarTower ℂ (Poly W) (Fock.Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Fock.Pol ι)] [SMulCommClass (Poly V) ℂ (Fock.Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Fock.Pol ι → Fock.Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {xs : DualPart} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {u : G → M →+ M}
  {E : Associated.{0} (Poly W) H C} {T : OrbitTable.{0,0} t xs C}

def layerLoss (E : Associated.{0} (Poly W) H C)
    (b : TargetMove (Poly V) (Poly W) H a) (xs : DualPart) (d : Compatible s u) (n : ℕ) : C :=
  let w : ThetaQuotient a u (diagonal (Poly V) (Poly W) a u).mkQ := ThetaQuotient.identity
  E.value (onKernel (w.project (preserves d xs) n)
    (TargetMove.project_equivariant (b.action_tmul u) w (preserves d xs) n))

variable [IsNoetherian (Poly V) M] {d : Compatible s u} {m : ℕ}
  {Y : Type} [AddCommGroup Y] [Module (Poly W) Y] {y : H → Y →+ Y}

/-- The formula specializes to the full Grothendieck group of stabilizer modules.
It uses positivity only for actual kernels. -/
theorem defect (U : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
    (ha : d.Algebraic) (e : T.Formula E) (hm : power M (input Q xs) m = ⊥)
    (f : Theta (Poly V) (Poly W) a u →ₗ[Poly W] Y)
    (hf : Function.Surjective f) (he : ∀ g x, f (b.action u g x) = y g (f x)) :
    E.valid y ∧ 0 ≤ E.value (onKernel f he) ∧ (∀ n, 0 ≤ layerLoss E b xs d n) ∧
    T.upper U c d m = E.value y + E.value (onKernel f he) +
      ∑ n ∈ Finset.range m, layerLoss E b xs d n := by
  have ht := admissible U c ha e hm
  obtain ⟨hy,hk,heq⟩ := exact_value E ht f hf he
  let p := (diagonal (Poly V) (Poly W) a u).mkQ
  let w : ThetaQuotient a u p := ThetaQuotient.identity
  have hp : b.Pairs p (b.action u) := b.action_tmul u
  let I := input Q xs
  have key (n : ℕ) :
      0 ≤ layerLoss E b xs d n ∧ T.lift U c (d.layer (preserves d xs) n) =
        E.value (hp.lower I n).modulo + layerLoss E b xs d n := by
    obtain ⟨hv,hv'⟩ := lift_layer U c ha e n
    rw [← hv']
    exact (exact_value E hv (w.project (preserves d xs) n) (w.project_onto (preserves d xs) n)
      (TargetMove.project_equivariant hp w (preserves d xs) n)).2
  refine ⟨hy,hk,fun n ↦ (key n).1,?_⟩
  rw [← heq,Associated.filtration ht (Image.part p I) (hp.stable I)
    (Image.step p I) (Image.start p I w.onto) m (Image.finish p I m hm),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ (key n).2

theorem no_loss {z x k : C} {l : ℕ → C} (hk : 0 ≤ k) (hl : ∀ n, 0 ≤ l n)
    (h : z = x + k + ∑ n ∈ Finset.range m, l n) :
    x = z ↔ k = 0 ∧ ∀ n < m, l n = 0 := by
  rw [h,add_assoc,eq_comm,add_eq_left]
  have hs := Finset.sum_nonneg (s := Finset.range m) (fun n _ ↦ hl n)
  rw [add_eq_zero_iff_of_nonneg hk hs,Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ hl n)]
  simp only [Finset.mem_range]

end BMSZ.AC
