import CombUnipotent.Orbit.ParabolicSharp
import CombUnipotent.Orbit.CornerReduction
import CombUnipotent.Orbit.MatrixInduction
import CombUnipotent.Orbit.JordanSimilarity

/-! # Reading induction directly from arbitrary parabolic matrices -/

noncomputable section

namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A : V →ₗ[ℂ] U}
  {T : W →ₗ[ℂ] U} {s : Kind} {L : Submodule ℂ V}

open SYD

variable {o : Bool} {k l : ℕ} {xs : DualPart}

theorem Sharp.of_columns {X : Module.End ℂ U} (hn : HasColumns N xs)
    (hx : HasColumns X (induce o k xs)) : Sharp o k N X := by
  have h₁ := hx.first_eq
  have h₂ := hx 2
  have h₃ := hx 3
  rw [induce,Triple.cols,first_cons,hn.first_eq] at h₁
  rw [induce,Triple.cols,hn.first_eq] at h₂ h₃
  change powerRank X 2 = (collapsed o k (finrank ℂ (ker N))).c + xs.tail.sum at h₂
  have hd := hn.size
  rw [sum_split,hn.first_eq] at hd
  constructor
  · cases o <;> simp [collapsed] at h₁ ⊢ <;> split_ifs at h₁ <;> simp only at h₁ <;> omega
  · cases o <;> simp [collapsed] at h₂ ⊢ <;> split_ifs at h₂ <;> simp only at h₂ <;> omega
  · rw [hn 1,List.drop_one,h₃]
    exact le_rfl

omit [FiniteDimensional ℂ V] in
theorem Sharp.mono {X Y : Module.End ℂ U} (h : Sharp o k N X)
    (hr : ∀ i, powerRank X i ≤ powerRank Y i) : Sharp o k N Y := by
  constructor
  · refine le_trans ?_ h.one
    have hh := hr 1
    rw [powerRank,powerRank,pow_one,pow_one] at hh
    have := X.finrank_range_add_finrank_ker
    have := Y.finrank_range_add_finrank_ker
    omega
  · exact h.two.trans (Nat.add_le_add_right (Nat.add_le_add_right (hr 2) _) _)
  · exact h.three.trans (hr 3)

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem Over.ranks {X Y : Module.End ℂ (U × V × W)} (h : Over H X Y) (i : ℕ) :
    powerRank X i = powerRank Y i := by
  obtain ⟨_,he,_⟩ := h
  exact Jordan.ranks_of_similar he.act i

namespace WittData
variable (Z : WittData C D H)
include Z

theorem sharp_normal (hs : RowType C s 0) (hn : RealElement C N)
    (hx : RealElement H (assemble C D N A T).block) (hL : Slice C N L)
    (hr : Sharp (orthogonal s) (finrank ℂ U) N (assemble C D N A T).block) :
    ∃ (A' : V →ₗ[ℂ] U) (T' : W →ₗ[ℂ] U),
      Over H (assemble C D N A T).block (assemble C D N A' T').block ∧
      (assemble C D N A' T').WittBlock C D (orthogonal s) H ∧ range (offDiagonal C D A') ≤ L ∧
      ∀ v ∈ ker N, A' v = A v := by
  obtain ⟨A',T',he,hl,hk,hf⟩ := Z.normalize hs hn hx hL
  obtain ⟨ha,ht,hc⟩ := Z.raw (he.real hx)
  refine ⟨A',T',he,Z.realize hn ha ht ?_,hl,hf⟩
  exact (Z.compatible hn.skew hc).representative hs.sign (hL.compl.disjoint.mono_right hl)
    hk (hr.mono fun i ↦ (he.ranks i).le)

theorem sharp_iff (hs : RowType C s 0) (hn : RealElement C N) (hc : HasColumns N xs)
    (hx : RealElement H (assemble C D N A T).block) :
    Sharp (orthogonal s) (finrank ℂ U) N (assemble C D N A T).block ↔
    HasColumns (assemble C D N A T).block (induceComplex s (finrank ℂ U) xs) := by
  refine ⟨fun hr ↦ ?_,Sharp.of_columns hc⟩
  obtain ⟨L,hl⟩ := hn.slice hs
  obtain ⟨A',T',he,hw,_⟩ := Z.sharp_normal hs hn hx hl hr
  exact fun i ↦ (he.ranks i).trans (hw.columns hc i)

/-- The signed orbit and the actual relative centralizer index of a raw
matrix are determined without any choice of slice in the statement. -/
theorem sharp_index (hs : RowType C s 0) (hn : RealElement C N) (he : N^l = 0)
    (hk : 0 < finrank ℂ U) (hx : RealElement H (assemble C D N A T).block)
    (hr : Sharp (orthogonal s) (finrank ℂ U) N (assemble C D N A T).block) :
    point (hx.read (l+2)) ∈ (inductionMap s (finrank ℂ U) (basis (hn.read l))).support ∧
    inductionMap s (finrank ℂ U) (basis (hn.read l)) (point (hx.read (l+2))) =
      orbitIndex H (assemble C D N A T).block (axis U V W) := by
  obtain ⟨L,hl⟩ := hn.slice hs
  obtain ⟨A',T',ho,hw,hL,_⟩ := Z.sharp_normal hs hn hx hl hr
  have hi := ho.index
  obtain ⟨_,hg,_⟩ := ho
  rw [hg.read hx hw.target,← hi]
  exact ⟨RealizesIn.mem ⟨A',T',hw,hL,rfl⟩ hs hn he hk,hw.induction_index hs he hk⟩

end WittData
end BMSZ.Orbit.Parabolic
