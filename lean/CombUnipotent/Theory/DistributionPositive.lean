import CombUnipotent.Theory.PrincipalSeries
import CombUnipotent.Theory.DistributionTransport

/-! # A virtual character in the block yields an actual filtration in the block -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open UnitaryLift (ShortExact)

namespace CharacterSpace.Block
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {G I : Type} [Group G]
    {A : CharacterSpace G} {X : Action G} (b : A.Block I)
    (ha : A ∈ D.characters G) (hc : A.ClosedUnderSubobjects)

/-- Count the simple constituents outside the block. Extension of the
functional off the span of simple characters is immaterial. -/
def outside (ha : A ∈ D.characters G) (hc : A.ClosedUnderSubobjects) :
    (A.test →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun i : A.Spectrum ↦
    if ∃ j, A.trace (b.π j) = i.val then (0 : ℂ) else 1)).comp
    (spectrum hc ha).expand.leftInverse

theorem outside_simple (hx : X ∈ A.cw) (hs : X.Simple) :
    b.outside ha hc (A.trace X) = if ∃ j, A.trace (b.π j) = A.trace X then 0 else 1 := by
  let i : A.Spectrum := ⟨A.trace X,X,hx,hs,rfl⟩
  let B := spectrum hc ha
  have h : B.expand (Finsupp.single i 1) = A.trace X := by
    rw [B.single,one_smul]
    exact i.property.choose_spec.2.2
  unfold outside
  rw [LinearMap.comp_apply,← h,LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (B.injective ha)),Finsupp.linearCombination_single,one_smul,h]

theorem outside_expand (w : I →₀ ℂ) : b.outside ha hc (b.expand w) = 0 := by
  simp only [expand,Finsupp.linearCombination_apply,Finsupp.sum,Function.comp_apply,
    map_sum,map_smul]
  apply Finset.sum_eq_zero
  intro i _
  rw [b.outside_simple ha hc (b.member i) (b.simple i),ite_eq_left ⟨i,rfl⟩,smul_zero]

theorem outside_length {X : Action A.category.G} (hx : X ∈ A.cw) (len : GoodCoinvariant.Length A.category X) :
    ∃ n : ℕ, b.outside ha hc (A.trace X) = n ∧
      (n = 0 → ∃ w, A.Filtration b.π X w) := by
  have add := hCharacterAdditive.out _ ha
  induction len with
  | zero hz =>
    exact ⟨0,by rw [add.1 _ hx hz,map_zero,Nat.cast_zero],fun _ ↦ ⟨_,.zero hx hz⟩⟩
  | @step U V W hu hv hw e hs _ ih =>
    obtain ⟨n,hn,r⟩ := ih hu
    rw [add.2 _ hu _ hv _ hw e,map_add,hn,b.outside_simple ha hc hw hs]
    split
    · rename_i H
      obtain ⟨j,hj⟩ := H
      refine ⟨n,add_zero _,fun he ↦ ?_⟩
      obtain ⟨m,hm⟩ := r he
      obtain ⟨p⟩ := simple_match ha hw (b.member j) hs (b.simple j) hj.symm
      exact ⟨_,.step j hm hv (b.member j) (e.across (.refl _) p)⟩
    exact ⟨n+1,by simp,fun h ↦ (Nat.succ_ne_zero n h).elim⟩

include ha hc in
theorem of_expansion (hr : GoodCoinvariant.Length A.category X) (hx : X ∈ A.cw)
    {v : I →₀ ℂ} (h : A.trace X = b.expand v) :
    ∃ w, A.Filtration b.π X w ∧ complexify w = v := by
  obtain ⟨n,hn,r⟩ := b.outside_length ha hc hx hr
  rw [h,b.outside_expand ha hc,eq_comm,Nat.cast_eq_zero] at hn
  obtain ⟨w,hw⟩ := r hn
  exact ⟨w,hw,b.injective ha ((hw.character ha).symm.trans h)⟩

end CharacterSpace.Block

end BMSZ.Theory
