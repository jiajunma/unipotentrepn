import CombUnipotent.Analysis.IntegralFockRealAxis

/-! # The two real paths on the Howe phase space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

open ClassicalSpace

variable {V W G H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {hd : P.IsHoweDual Q}
  {D : Adapted (P.howeSpace Q hd) l}
  {σ : G →* P.realGroup} {η : H →* Q.realGroup}
  {Ω : Heisenberg.Oscillator (G × H) l}
  {γ : ℝ → G} {δ : ℝ → H}
  (hA : Symplectic.Implements D σ η Ω)

def pushSource (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Module.End ℂ V →ₗ[ℂ] Module.End ℂ (W →ₗ[ℂ] V) :=
  LinearMap.llcomp ℂ W V V

def pushTarget (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module.End ℂ W →ₗ[ℂ] Module.End ℂ (W →ₗ[ℂ] V) :=
  -(LinearMap.llcomp ℂ W W V).flip

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] in
theorem pushSource_eq (X : Module.End ℂ V) : pushSource W X = lie 0 X := by
  ext f x
  simp [pushSource,lie_apply]

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] in
theorem pushTarget_eq (X : Module.End ℂ W) : pushTarget V X = lie X 0 := by
  ext f x
  simp [pushTarget,lie_apply]

def sourceLine (hA : Symplectic.Implements D σ η Ω) (Y : Axis η δ) : Line D where
  move t := Ω.atPoint (1,δ t)
  one v := by rw [Y.zero]; exact Ω.one _
  add t s v := by rw [Y.add]; simpa using Ω.mul (1,δ t) (1,δ s) v
  strong u := (Ω.strong u).comp (continuous_const.prodMk Y.cont)
  phase t := pair hd 1 (η (δ t))
  zero := by rw [Y.zero,map_one]; rfl
  cover t x z := by simpa only [map_one] using hA (1,δ t) x z
  Z := pushSource W Y.Z.val
  lie := by rw [pushSource_eq]; exact lie_mem hd P.g.zero_mem Y.Z.prop.1
  diff f L := Y.tangent ((L.comp (LinearMap.applyₗ f)).comp (pushSource W))

def targetLine (hA : Symplectic.Implements D σ η Ω) (Y : Axis σ γ) : Line D where
  move t := Ω.atPoint (γ t,1)
  one v := by rw [Y.zero]; exact Ω.one _
  add t s v := by rw [Y.add]; simpa using Ω.mul (γ t,1) (γ s,1) v
  strong u := (Ω.strong u).comp (Y.cont.prodMk continuous_const)
  phase t := pair hd (σ (γ t)) 1
  zero := by rw [Y.zero,map_one]; rfl
  cover t x z := by simpa only [map_one] using hA (γ t,1) x z
  Z := pushTarget V Y.Z.val
  lie := by rw [pushTarget_eq]; exact lie_mem hd Y.Z.prop.1 Q.g.zero_mem
  diff f L := by
    let B : Module.End ℂ W →ₗ[ℂ] ℂ := (L.comp (LinearMap.applyₗ f)).comp
      (LinearMap.llcomp ℂ W W V).flip
    have ht := (Y.tangent B).scomp_of_eq (0 : ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
    simp only [Function.comp_def,Pi.neg_apply,Y.inverse,map_inv,neg_smul,one_smul] at ht
    rw [pushTarget_eq,lie_apply,LinearMap.zero_comp,zero_sub,map_neg]
    exact ht

theorem compact_unitary {E : Type*} [AddCommGroup E] [Module ℂ E]
    {C : ClassicalSpace E} (D : Adapted C l) (g : C.realGroup)
    (hg : g.val ∈ C.compactGroup) (T : Implementer l)
    (h : ∀ x z, T.sym (Symplectic.point x z) = Symplectic.point (D.act g x) z) :
    T.UnitaryFrame := by
  intro v
  let x := (D.rotation g hg).symm (Symplectic.join v 0)
  have hx : D.act g x = Symplectic.join v 0 := (D.rotation g hg).apply_symm_apply _
  refine ⟨(Symplectic.point x 0).q,(Symplectic.point x 0).p,fun t ↦ ?_,fun t ↦ ?_⟩
  · change T.sym (Symplectic.point (t • x) 0) = _
    rw [h,map_smul,hx]
    apply Point.ext <;> simp [Symplectic.point,Symplectic.join,qline] <;> rfl
  rw [← point_turn,h,map_smul,show D.act g (turn l x) = turn l (D.act g x) from
    D.commutes g hg x,hx]
  apply Point.ext <;> simp [Symplectic.point,Symplectic.join,pline,turn] <;> rfl

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
