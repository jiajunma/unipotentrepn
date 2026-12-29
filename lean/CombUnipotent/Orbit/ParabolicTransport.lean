import CombUnipotent.Orbit.LevelTransport
import CombUnipotent.Orbit.ParabolicRecognition
import CombUnipotent.Orbit.ParabolicFixed

/-!
# The ambient orbit relation on a sharp parabolic fibre

The flag can be recovered as the whole appropriate level, or as a
null hyperplane in that level. In the second case one may compose with
a centralizing real isometry, without changing the ambient orbit.
-/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem RealBlock.over_iff {P Q : Parabolic U V W} {o : Bool}
    (hp : P.RealBlock C D o H) (hq : Q.RealBlock C D o H)
    (hN : P.N = Q.N) :
    Over H P.block Q.block ↔ RealOrbit H P.block Q.block := by
  refine ⟨fun ⟨e,he,_⟩ ↦ ⟨e,he⟩,?_⟩
  rintro ⟨e,he⟩
  have hd := hq.triple
  by_cases hk : finrank ℂ (ker Q.N) ≤ finrank ℂ U
  · rw [collapsed,ite_eq_left hk] at hd
    split at hd
    · rename_i hex
      simp only [Bool.and_eq_true,beq_iff_eq] at hex
      have hε : H.ε = 1 := by rw [hq.symmetry,hq.sign,hex.1]; rfl
      have hc := congrArg Triple.a hd
      have hl := congrArg Triple.b hd
      simp only at hc hl
      have hh : DoubleLevel H Q.block (axis U V W) 0 := by
        refine ⟨hq.lie,hq.real,hq.stable,axis_zero Q,by rw [dim_axis]; omega,
          by simp only [dim_axis,Nat.reduceAdd]; omega,?_,hq.iso_zero⟩
        intro x y
        change H.B x y = H.B y x
        rw [H.B_swap x y,hε,one_mul]
      exact hh.align_zero hε he (axis_zero P) (fun w hw ↦ hp.iso_zero w w hw hw)
    · have hc := congrArg Triple.a hd
      simp only at hc
      exact ⟨e,he,he.axis_exact (axis_zero P) (axis_zero Q) (by rw [dim_axis]; omega)⟩
  · have hl := lt_of_not_ge hk
    have hp' : finrank ℂ U < finrank ℂ (ker P.N) := by rwa [hN]
    rw [collapsed,ite_eq_right hk] at hd
    split at hd
    · rename_i hex
      simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hex
      have hε : H.ε = -1 := by rw [hq.symmetry,hq.sign,hex.1]; rfl
      exact (hq.symplectic_level hl hex.1 hex.2).align_one hε he (hp.axis_one hp')
        (fun w hw ↦ hp.iso_one hp' w w hw hw)
    · have hc := congrArg Triple.b hd
      simp only at hc
      exact ⟨e,he,he.axis_exact (hp.axis_one hp') (hq.axis_one hl) (by rw [dim_axis]; omega)⟩

namespace WittData
variable (Z : WittData C D H)
include Z

theorem sharp_over_iff (hs : RowType C s 0) (hn : RealElement C N)
    (hx : RealElement H (assemble C D N A T).block)
    (hy : RealElement H (assemble C D N A' T').block)
    (hr : Sharp (orthogonal s) (finrank ℂ U) N (assemble C D N A T).block) :
    Over H (assemble C D N A T).block (assemble C D N A' T').block ↔
      RealOrbit H (assemble C D N A T).block (assemble C D N A' T').block := by
  refine ⟨fun ⟨e,he,_⟩ ↦ ⟨e,he⟩,fun he ↦ ?_⟩
  obtain ⟨L,hL⟩ := hn.slice hs
  obtain ⟨B,R,hf,hb,_⟩ := Z.sharp_normal hs hn hx hL hr
  obtain ⟨B',R',hg,hb',_⟩ := Z.sharp_normal hs hn hy hL
    (hr.mono fun i ↦ (he.ranks i).le)
  refine hf.trans (Over.trans ((hb.toRealBlock.over_iff hb'.toRealBlock rfl).mpr ?_) hg.symm)
  obtain ⟨f,hf,_⟩ := hf
  obtain ⟨g,hg,_⟩ := hg
  exact RealOrbit.trans (RealOrbit.symm ⟨f,hf⟩) (he.trans ⟨g,hg⟩)

theorem sharp_corner_iff (hs : RowType C s 0) (hn : RealElement C N)
    (hd : Disjoint (range N) (range (offDiagonal C D A)))
    (hx : RealElement H (assemble C D N A T).block)
    (hy : RealElement H (assemble C D N A T').block)
    (hr : Sharp (orthogonal s) (finrank ℂ U) N (assemble C D N A T).block) :
    RealOrbit H (assemble C D N A T).block (assemble C D N A T').block ↔
      CornerOrbit D (Z.off_real (Z.raw hx).1).ker T T' :=
  (Z.sharp_over_iff hs hn hx hy hr).symm.trans (Z.prop_A_5_b hs hn hd hx hy)

end WittData
end BMSZ.Orbit.Parabolic
