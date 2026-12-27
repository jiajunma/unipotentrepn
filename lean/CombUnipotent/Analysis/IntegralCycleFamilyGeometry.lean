import CombUnipotent.Analysis.IntegralCycleFamilyUpper
import CombUnipotent.Analysis.IntegralCycleReflectionModel

/-! # The geometric step on the actual input of either smooth lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {G H : Type} [Group G] [Group H] {S A : ClassicalGroup} {xs : DualPart}
  {s : PolarOrbit.Cover G A.space} {t : PolarOrbit.Cover H S.space}
  {η : G →* ℂ} {ν : H →* ℂ} {γ : RootType}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {w : MarkedCycle}
  (J : Indexed (dualCover t) (orbitRanks S.space xs))
  {τ : S.native.K → H} (hτ : Covers (dualCover t) τ)
  (fS : (S.native.cover.proj.ker : Set S.G).Finite)

def Law (s : PolarOrbit.Cover G A.space) (t : PolarOrbit.Cover H S.space)
    (η : G →* ℂ) (ν : H →* ℂ) : Prop :=
  (∃ γ, S.sig.kind = ordinary γ ∧
    Vacuum s t γ A.space.gradingSignature S.space.gradingSignature η ν) ∨
    quaternionic S.sig.kind ∧ StarVacuum s t ∧ η = 1 ∧ ν = 1

theorem Law.left (h : Law s t η ν) : Normal s η ∧ Correction s η := by
  rcases h with ⟨_,_,a⟩|⟨_,a,rfl,_⟩
  · exact ⟨normal_source a,correction a⟩
  exact ⟨(star_normals a).1,star_correction a⟩

theorem Law.right (h : Law s t η ν) :
    Normal (dualCover t) ν ∧ Correction (dualCover t) ν := by
  rcases h with ⟨_,_,a⟩|⟨_,a,_,rfl⟩
  · exact ⟨normal_target a,target_correction a⟩
  exact ⟨(star_normals a).2,target_star_correction a⟩

variable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {r : A.G →* (X →L[ℂ] X)} {l : ℕ} (Ω : Oscillator (S.G × A.G) l)
  (fA : (A.native.cover.proj.ker : Set A.G).Finite)
  {ρ : A.native.K → G} (hρ : Covers s ρ)
  (hK : PolynomialActions.CompactAgreement Ω s t S.native.defining.data.rep
    A.native.defining.data.rep A.native.K.subtype S.native.K.subtype ρ τ)
  (D : Symplectic.DualPair S.native.defining A.native.defining Ω)
  {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (MvPolynomial ι ℂ)] [Algebra (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly A.V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly S.V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {bb : TargetMove (Poly A.V) (Poly S.V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  (U : PolynomialActions s t β aa bb) (c : Polarized S.space A.space xs α β)

variable (L : Indexed s (source A.space xs)) (hdual : A.sig.kind = S.sig.kind.dual)
  (hp : Partition (BMSZ.Orbit.orthogonal S.sig.kind) xs) (hv : Law s t η ν)
  (hu : Layers.Admits A.dk A.native.K.subtype r)
  (h : Marked L hρ fA r η w)

include D hK hdual hp hv hu h in
theorem chart (U : PolynomialActions s t β aa bb) (c : Polarized S.space A.space xs α β) :
    Dominated J hτ fS (Symplectic.full Ω r) ν
      (MYD.formula S.sig.kind xs A.space.gradingSignature S.space.gradingSignature w) := by
  obtain ⟨hw,F,g,hf,hy⟩ := h
  obtain ⟨hN,⟨m,hm⟩,v,he,d,ha⟩ := valid_iff.mp hf
  rw [← he] at hy
  have := hu.separated
  refine smooth J hτ fS Ω fA hρ hK D U c hu g he ha hm ?_
    (hw.formula (paired_fibre L hy) _ _ _)
  obtain ⟨hx,_,hl⟩ := below_pair L (kind A) hv.left.2 hv.left.1 hρ ha hm hy le_rfl
    (fun i ↦ hw.weak_le_one i)
  have hz : ((L.reduced hv.left.1).associated hρ).value (v ∘ ρ) = w :=
    paired_unique L (kind A) hv.left.2 hx hy rfl
  have hs := valid A
  have ht := valid S
  rw [hdual] at hs
  have hr := kind S
  rcases hv with ⟨γ,hk,a⟩|⟨hq,a,rfl,rfl⟩
  · rw [hk] at hs ht hr hp ⊢
    have hε : S.space.ε = S.space.d := by
      rw [hr.2,hr.1]
      cases γ <;> rfl
    rw [← hz]
    exact ordinary_paired U c L J hρ ha hm hr.1 hε hp a hs ht hl
  rw [← hz]
  exact star_paired U c L J hρ ha hm hr hq hp a hs ht hl

include D hK hdual hp hv hu h in
/-- Apply the same theorem to either leg of a doubling diagram, using only
the actual class on that leg's input. -/
theorem geometric (hd : DualPart.RegularDescent xs (finrank ℂ A.V))
    (ht : xs.sum = finrank ℂ S.V) :
    Dominated J hτ fS (Symplectic.full Ω r) ν
      (MYD.formula S.sig.kind xs A.space.gradingSignature S.space.gradingSignature w) := by
  let W := S.space.polarization A.space
  let I := Fin (finrank ℂ W)
  let f : (I → ℂ) ≃ₗ[ℂ] W := (Module.finBasis ℂ W).equivFun.symm
  let b := W.subtype.comp f.toLinearMap
  let u := (S.space.bilAdjoint A.space).comp b
  let _ := (pullback u b).toAlgebra
  let _ := (pullback b u).toAlgebra
  have h₁ := SquareRoot.towers u b
  have h₂ := SquareRoot.towers b u
  have hb : LinearMap.range b = W := by
    unfold b
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr f.surjective,Submodule.map_top,
      Submodule.range_subtype]
  have hk : LinearMap.ker b = ⊥ :=
    LinearMap.ker_eq_bot.mpr (W.subtype_injective.comp f.injective)
  have c : Polarized S.space A.space xs u b := ⟨D.howe,hb,hk,fun _ ↦ rfl,hd,ht,rfl,rfl⟩
  exact chart J hτ fS Ω fA hρ hK D L hdual hp hv hu h (Native.actions c s t) c

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
