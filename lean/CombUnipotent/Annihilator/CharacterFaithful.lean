import CombUnipotent.Annihilator.SimpleDiscrete

/-! # Formal characters separate the simple highest weight classes -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y)

theorem top_value (ν : B.Weight) : R.profile (Y.obj (Z.label ν)) ν = 1 := by
  rw [Flag.Roots.profile,R.simple_line R.lowered R.positive_cartan (Z.quotient ν),Nat.cast_one]

theorem vanishes_below (H : B.h) (he : ∀ a : R.positive, 1 ≤ (a.val H).re)
    (ν μ : B.Weight) (hle : (ν H).re ≤ (μ H).re) (hne : ν ≠ μ) :
    R.profile (Y.obj (Z.label ν)) μ = 0 := by
  have ht : B.spaceAt (Y.obj (Z.label ν)) (μ-R.rho) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    by_contra hn
    obtain ⟨v,_,hy,hg⟩ := (Z.quotient ν).2
    obtain ⟨m,hm⟩ := R.weight_le R.lowered (ν := ν) (M := Y.obj (Z.label ν))
      (v := v) ⟨hy,hg⟩ hx hn
    have hnz : m ≠ 0 := fun hz ↦ hne (sub_eq_zero.mp (by rwa [hz,R.total_zero] at hm))
    have hpos := R.total_pos H he m hnz
    rw [← hm,LinearMap.sub_apply,Complex.sub_re,sub_pos] at hpos
    exact hpos.not_ge hle
  rw [Flag.Roots.profile,ht,finrank_bot,Nat.cast_zero]

include Z in
theorem faithful_character : Function.Injective (R.character Y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro g hg
  by_contra hn
  let b := irrBasis I
  have hb : b.repr g ≠ 0 := fun e ↦ hn (b.repr.injective (e.trans (map_zero _).symm))
  choose μ hμ using Z.label_surjective
  obtain ⟨H,he⟩ := R.positive_cartan
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (b.repr g).support (fun j ↦ (μ j H).re)
    (Finsupp.support_nonempty_iff.mpr hb)
  have aux (j : I) : R.character Y (b j) = R.profile (Y.obj (Z.label (μ j))) := by
    rw [hμ]
    exact R.character_simple j
  have ht := congrFun hg (μ i)
  rw [← Flag.decomposition b g,map_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem i hi] at ht
  · rw [map_smul,Pi.smul_apply,aux,Z.top_value,smul_eq_mul,mul_one] at ht
    exact Finsupp.mem_support_iff.mp hi ht
  · intro j hj hji
    have hne : μ j ≠ μ i := fun h ↦ hji ((hμ j).symm.trans ((congrArg Z.label h).trans (hμ i)))
    rw [map_smul,Pi.smul_apply,aux,Z.vanishes_below H he _ _ (hmax _ hj) hne,smul_zero]


end Standards
end BMSZ.Counting.Continuation.AV
