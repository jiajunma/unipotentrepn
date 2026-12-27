import CombUnipotent.Analysis.IntegralCycleReflectionChange
import CombUnipotent.Analysis.IntegralCycleTwistLayers

/-! # The two orthogonal determinant characters preserve the full admissible pairing -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS
open BMSZ.Orbit.MYD
open scoped Classical Fibres

universe u
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C}
  {η : G →* ℂ} {b : Kind} {xs : DualPart} {O : OrbitRanks V xs}
  {K : Type*} {ρ : K → G} {M : Type u} [AddCommGroup M] [Module (Poly V) M]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}
  {d : Polarized.Compatible s v}

open Characters _root_.ACResult

theorem fibre_scale (d : Polarized.Compatible s v) (χ : G →* ℂ)
    {g : G} {x : Module.End ℂ V} (hg : (s.rep g⁻¹).conj x = x) :
    (multiplied d χ).fibre hg = χ g • d.fibre hg := by
  apply LinearMap.ext
  intro y
  obtain ⟨m,rfl⟩ := (multiple M (point x).asIdeal).mkQ_surjective y
  change (multiple M (point x).asIdeal).mkQ (χ g • v g m) =
    χ g • (multiple M (point x).asIdeal).mkQ (v g m)
  rw [LinearMap.map_smul_of_tower]

theorem scale_admissible (d : Polarized.Compatible s v) (χ : G →* ℂ)
    (hχ : ∀ g, χ g * χ g = 1) {x : Module.End ℂ V} (hx : FibreAdmissible d x) :
    FibreAdmissible (multiplied d χ) x := by
  intro p hp k hk m φ
  have he (z) : ((multiplied d χ).fibre (inverse_fixes (hk.central z))) ^ 2 =
      (d.fibre (inverse_fixes (hk.central z))) ^ 2 := by
    rw [fibre_scale,pow_two,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul,hχ,one_smul]
  simp only [he]
  exact hx p hp k hk m φ

theorem scale_layer (d : Polarized.Compatible s v) (χ : G →* ℂ)
    (hχ : ∀ g, χ g * χ g = 1) {w : G → M →+ M} (e : Polarized.Compatible s w)
    (hu : w = scale χ v) {x : Module.End ℂ V} (hx : FibreAdmissible d x) :
    FibreAdmissible e x := by
  subst w
  exact scale_admissible d χ hχ hx

variable [FiniteDimensional ℂ V]

theorem grade_character_square (s : PolarOrbit.Cover G C)
    (hd : C.d = 1) (p q : ℕ) (g : G) :
    Characters.character s p q g * Characters.character s p q g = 1 := by
  change factor C (s.rep g) p q * factor C (s.rep g) p q = 1
  rw [factor,mul_mul_mul_comm,← mul_pow,← mul_pow,
    grade_square hd (s.compact g) (.inl rfl),
    grade_square hd (s.compact g) (.inr rfl),one_pow,one_pow,one_mul]

variable (J : Indexed s O) (hn : Normal s η) (hr : Realizes C b) (hc : Correction s η)
  (hρ : Covers s ρ) (hd : C.d = 1) (hε : C.ε = 1)
  [IsNoetherian (Poly V) M] {r : ℕ} (ha : d.Algebraic)
  (hm : power M (output C xs) r = ⊥)

section Polynomial
include hd hε hn hr hc ha hm

theorem pair_character (p q : ℕ)
    (hl : ∀ n < r, ∀ i : O.points, FibreAdmissible (d.layer (preserve d xs) n) (O.matrix i)) :
    ((associated J hρ).value (scale (Characters.character s p q) v ∘ ρ),
      linearTwist ((-1)^p) ((-1)^q) (((J.reduced hn).associated hρ).value (v ∘ ρ))) ∈
      paired s O b η := by
  let χ := Characters.character s p q
  have he := grade_character_square s hd p q
  have hh : (((J.reduced hn).associated hρ).via ρ).valid v :=
    valid_iff.mpr ⟨inferInstance,⟨r,hm⟩,v,rfl,d,ha⟩
  have ht := (J.twist_value hn hρ hd hε p q ha hh).2
  change ((J.reduced hn).associated hρ).value (scale χ v ∘ ρ) =
    linearTwist ((-1)^p) ((-1)^q) (((J.reduced hn).associated hρ).value (v ∘ ρ)) at ht
  rw [← ht]
  apply pair_associated J hn hr hc hρ (algebraic ha p q) hm
  intro n h i
  exact scale_layer _ χ he _ (layer_scale _ _ _) (hl n h i)

theorem twist_pair (p q : ℕ) {w : MarkedCycle}
    (hp : ((associated J hρ).value (v ∘ ρ),w) ∈ paired s O b η)
    (hw : MultiplicityFree w) :
    ((associated J hρ).value (scale (Characters.character s p q) v ∘ ρ),
      linearTwist ((-1)^p) ((-1)^q) w) ∈ paired s O b η := by
  obtain ⟨hx,_,hl⟩ := below_pair J hr hc hn hρ ha hm hp le_rfl (fun i ↦ hw.weak_le_one i)
  have he : ((J.reduced hn).associated hρ).value (v ∘ ρ) = w := paired_unique J hr hc hx hp rfl
  rw [← he]
  exact pair_character J hn hr hc hρ hd hε ha hm p q hl

end Polynomial

omit [IsNoetherian (Poly V) M] in
include hd hε hn hr hc in
theorem compact_pair (p q : ℕ) {u : K → M →+ M} {w : MarkedCycle}
    (hu : Valid s ρ xs u) (hp : ((associated J hρ).value u,w) ∈ paired s O b η)
    (hw : MultiplicityFree w) :
    let f := scale (fun k ↦ Characters.character s p q (ρ k)) u
    Valid s ρ xs f ∧ ((associated J hρ).value f,linearTwist ((-1)^p) ((-1)^q) w)
      ∈ paired s O b η := by
  obtain ⟨hN,⟨n,hm⟩,v,rfl,d,ha⟩ := valid_iff.mp hu
  exact ⟨valid_iff.mpr ⟨hN,⟨n,hm⟩,_,rfl,_,algebraic ha p q⟩,
    twist_pair J hn hr hc hρ hd hε ha hm p q hp hw⟩

omit [IsNoetherian (Poly V) M] in
include hd hε hn hr hc in
theorem det_predecessor {u : K → M →+ M} (τ : PBP) (wp : PPSet) (δ : Bool)
    (hu : Valid s ρ xs u)
    (hp : ((associated J hρ).value u,(τ.cycle wp).realize) ∈ paired s O b η) :
    let f := if δ then scale (fun k ↦ LinearMap.det (s.rep (ρ k)).toLinearMap) u else u
    Valid s ρ xs f ∧ ((associated J hρ).value f,SectionTen.source (τ.cycle wp).realize δ)
      ∈ paired s O b η := by
  cases δ
  · exact ⟨hu,hp⟩
  have hh := compact_pair J hn hr hc hρ hd hε 1 1 hu hp
    (MultiplicityFree.realize (τ.cycle_multiplicity wp))
  simpa only [SectionTen.source,ite_true,pow_one,Characters.character_det] using hh

section Filtered

open Symplectic.Two.Fock

variable {D I X : Type*} [Group K] [Group D] [Fintype I]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [ContinuousSMul ℂ X]
  {i : K →* D} {t : D → X →L[ℂ] X} {P : Paths V D I} {F : Layers V X}
  (hf : Layers.Good P i t F) (hP : P.Doubles)

include hd hε hn hr hc hP

theorem filtered_pair (p q : ℕ) (χ : D →* ℂ) (hχ : ∀ g, χ g * χ g = 1)
    (he : ∀ k, χ (i k) = Characters.character s p q (ρ k))
    {w : MarkedCycle} (hu : Valid s ρ xs hf.compact)
    (hp : ((associated J hρ).value hf.compact,w) ∈ paired s O b η)
    (hw : MultiplicityFree w) :
    ∃ f : Layers.Good P i (byCharacter χ t) F, Valid s ρ xs f.compact ∧
      ((associated J hρ).value f.compact,linearTwist ((-1)^p) ((-1)^q) w) ∈ paired s O b η := by
  let f := hf.character hP χ hχ
  have hf' : f.compact = scale (fun k ↦ Characters.character s p q (ρ k)) hf.compact := by
    funext k
    apply AddMonoidHom.ext
    intro y
    obtain ⟨v,rfl⟩ := F.lower.mkQ_surjective y
    change F.lower.mkQ (f.sequence k v) =
      Characters.character s p q (ρ k) • F.lower.mkQ (hf.sequence k v)
    rw [← map_smul]
    apply congrArg F.lower.mkQ
    apply Subtype.ext
    funext n
    change χ (i k) • t (i k) (v.val n) = Characters.character s p q (ρ k) • t (i k) (v.val n)
    rw [he]
  refine ⟨f,?_⟩
  rw [hf']
  exact compact_pair J hn hr hc hρ hd hε p q hu hp hw

theorem filtered_det (π : D →* C.realGroup) (he : ∀ k, s.rep (ρ k) = (π (i k)).val)
    (τ : PBP) (wp : PPSet) (δ : Bool) (hu : Valid s ρ xs hf.compact)
    (hp : ((associated J hρ).value hf.compact,(τ.cycle wp).realize) ∈ paired s O b η) :
    ∃ f : Layers.Good P i (if δ then byCharacter (Moment.determinant π) t else t) F,
      Valid s ρ xs f.compact ∧
      ((associated J hρ).value f.compact,SectionTen.source (τ.cycle wp).realize δ)
        ∈ paired s O b η := by
  cases δ
  · exact ⟨hf,hu,hp⟩
  have he' (k) : Moment.determinant π (i k) = Characters.character s 1 1 (ρ k) := by
    rw [Characters.character_det,he]
    rfl
  simpa only [SectionTen.source,ite_true,pow_one] using
    filtered_pair J hn hr hc hρ hd hε hf hP 1 1 (Moment.determinant π)
      (fun g ↦ full_square (π g)) he' hu hp (MultiplicityFree.realize (τ.cycle_multiplicity wp))

end Filtered

open InductionStep Symplectic

theorem native_pair {S : Stage} {s : PolarOrbit.Cover G S.space}
    {r : S.native.K → G} {O : OrbitRanks S.V xs} (J : Indexed s O)
    (hn : Normal s η) (hc : Correction s η)
    (hρ : Covers s r) (hr : ∀ k, s.rep (r k) = (S.native.defining.data.rep k).val)
    (hs : OrthogonalSign S) (hb : Realizes S.space b)
    {I X : Type*} [Fintype I] [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [ContinuousSMul ℂ X] {P : Paths S.V S.G I} {F : Layers S.V X}
    {t : S.G →* (X →L[ℂ] X)} (hf : Layers.Good P S.native.K.subtype (⇑t) F)
    (hP : P.Doubles) (p q : ℕ) (χ : UnitaryCharacter S.G)
    (he : ∀ k : S.native.K, χ.val k = restriction S k p q)
    {w : MarkedCycle} (hu : Valid s r xs hf.compact)
    (hp : ((associated J hρ).value hf.compact,w) ∈ paired s O b η)
    (hw : MultiplicityFree w) :
    ∃ f : Layers.Good P S.native.K.subtype (⇑(χ.twist t)) F,
      Valid s r xs f.compact ∧
      ((associated J hρ).value f.compact,linearTwist ((-1)^p) ((-1)^q) w) ∈ paired s O b η := by
  have hε : S.space.ε = 1 := by
    rw [S.native.matched.eps,BMSZ.Analysis.Polar.Lie.sign]
    rcases hs with h|h <;> simp [BMSZ.Analysis.Polar.Lie.diagonal,h]
  have he' (k : S.native.K) :
      χ.val (S.native.K.subtype k) = Characters.character s p q (r k) := by
    change χ.val k = factor S.space (s.rep (r k)) p q
    rw [hr,he]
    rfl
  exact filtered_pair J hn hb hc hρ (native_sign S hs) hε hf hP p q χ.val
    (Characters.quadratic S hs χ.val he) he' hu hp hw

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
