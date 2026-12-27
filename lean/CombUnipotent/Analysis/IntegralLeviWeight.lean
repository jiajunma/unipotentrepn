import CombUnipotent.Analysis.IntegralLeviQuotient

/-! # Reading all sign spaces in a diagonal basis -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}

variable [Fintype ι] (B : Module.Basis ι ℂ Y)
omit [FiniteDimensional ℂ Y]

variable {J : Type*} [Fintype J]

theorem diagonal_card {w : J → Module.End ℂ Y} {a : ι → J → ℂ}
    (h : ∀ i j, w j (B i) = a i j • B i) (ε : J → Bool)
    {S : ι → Prop} [DecidablePred S] (hs : ∀ i, S i ↔ ∀ j, a i j = bit (ε j)) :
    finrank ℂ (space (fun j ↦ w j) Finset.univ ε) = Fintype.card (Subtype S) := by
  let f (i : Subtype S) := B i.val
  have he : space (fun j ↦ w j) Finset.univ ε = Submodule.span ℂ (Set.range f) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      rw [← B.sum_repr x]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : S i
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
      rw [hs] at hi
      push Not at hi
      obtain ⟨j,hj⟩ := hi
      have he := diagonal_coord B (a := fun i ↦ a i j) (fun i ↦ h i j) i x
      rw [show w j x = bit (ε j) • x from hx j (Finset.mem_univ _),map_smul,smul_eq_mul] at he
      have hz := (mul_eq_zero.mp (show (bit (ε j) - a i j) * B.coord i x = 0 by
        rw [sub_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hj.symm)
      rw [← Module.Basis.coord_apply,hz,zero_smul]
      exact Submodule.zero_mem _
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    intro j _
    exact (h i j).trans (by rw [(hs i).mp i.prop j])
  rw [he]
  exact finrank_span_eq_card (B.linearIndependent.comp (Subtype.val : Subtype S → ι)
    Subtype.val_injective)

theorem card_sum (S : ι → Prop) : (Fintype.card (Subtype S) : ℤ) =
    ∑ i, if S i then 1 else 0 := by
  rw [← Finset.sum_filter,Finset.sum_subtype (p := S) (F := inferInstance) _ (by simp)]
  simp

variable (T : RowTests s x) {k : Kind} {E F : ILS}

omit [FiniteDimensional ℂ V] in
theorem diagonal_weight (hr : Realizes C k) (he : Fits C x E)
    (hf : Fits C x F) (ht : MYD.Typed k F) (η : G →* ℂ)
    {w : T.rows → Module.End ℂ Y} {a : ι → T.rows → ℂ}
    (h : ∀ i j, w j (B i) = a i j • B i) :
    (weight T η E).value (fun j ↦ w j) F.marked =
      ∑ i, if testValues T η (a i) F then 1 else 0 := by
  rw [coefficient T hr he hf ht]
  let w' (j) := scalar T η j • w j
  let a' (i) (j) := scalar T η j * a i j
  have hw (i) (j) : w' j (B i) = a' i j • B i := by
    rw [show w' j = _ from rfl,LinearMap.smul_apply,h,smul_smul]
  have hs (i) : testValues T η (a i) F ↔ ∀ j, a' i j = bit (pattern T F j) := by
    unfold testValues a'
    apply forall_congr'
    intro j
    rw [scalar,pattern_bit]
    constructor
    · intro h
      rw [h,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
    intro h
    rw [← h,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
  exact (congrArg (Nat.cast : ℕ → ℤ) (diagonal_card B hw _ hs)).trans (card_sum _)

end BMSZ.Analysis.SectionTen.Moment.Cycle
