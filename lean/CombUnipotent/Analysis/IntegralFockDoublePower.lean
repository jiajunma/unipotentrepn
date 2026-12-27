import CombUnipotent.Analysis.IntegralFockDouble

/-! # A continuous square for the positive family attached to a single defining space -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic Symplectic.Two ClassicalSpace
  SectionTen.Moment.Fock.Schrodinger

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel K} {a : Signature}
  (X : Extension G M a) [IsTopologicalGroup G] [T2Space G]

variable [IsTopologicalGroup K] [LocallyCompactSpace G]
  (hf : (X.cover.proj.ker : Set G).Finite)
  {l : ℕ} (A : Canonical.Action G l) (Q : G → ℂ)
  (hk : ∀ k ∈ Kernel.compact X.defining.data.rep, (A.lift k).UnitaryFrame)
  (hm : ∀ g k, k ∈ Kernel.compact X.defining.data.rep → Q (g*k) = Q g * Q k)
  (ht : ∀ {γ : ℝ → G}, SectionTen.Moment.Fock.Schrodinger.Axis X.defining.data.rep γ →
    ∀ g u, (A.phase g (γ u) : ℂ)^2 * Q (g * γ u) = Q g)

def gradeCharacter : Kernel.compact X.defining.data.rep →* ℂ where
  toFun k := gradeDet X.defining k
  map_one' := gradeDet_kernel (A := X.defining) (X.defining.data.rep.map_one)
  map_mul' k b := by
    rw [Subgroup.coe_mul,gradeDet,gradeDet,gradeDet,map_mul,
      CompactLine.positive_mul _ _ b.property,map_mul]

include hf hk hm ht in
theorem square_of_compact
    (hs : ∀ k : Kernel.compact X.defining.data.rep, gradeDet X.defining k * Q k = 1) :
    ∃ S : A.multiplier.Square, ∀ k : Kernel.compact X.defining.data.rep,
      S.value k = gradeDet X.defining k := by
  let K' := Kernel.compact X.defining.data.rep
  have : CompactSpace K' := X.compact
  have hg : Continuous X.gradeCharacter := X.continuous_gradeDet.comp continuous_subtypeVal
  have h₁ (g) (hg' : g ∈ K') (k) (hk' : k ∈ K') :
      gradeDet X.defining (g*k) = gradeDet X.defining g * gradeDet X.defining k :=
    map_mul X.gradeCharacter ⟨g,hg'⟩ ⟨k,hk'⟩
  obtain ⟨z,hz,hp⟩ := X.polar_character hf (gradeDet X.defining) h₁ hg
  have hcomp (k : K') : z k.val = gradeDet X.defining k.val := by
    obtain ⟨_,γ,⟨U⟩,_⟩ := X.polar_axis hf 1
    simpa only [U.zero,mul_one] using hp k _ U 0
  have hn (g) : ‖z g‖ = 1 := by
    obtain ⟨k,γ,⟨U⟩,rfl⟩ := X.polar_axis hf g
    rw [hp _ _ U]
    exact compact_norm _ hg k
  have hq (g) : z g * Q g = 1 := by
    obtain ⟨k,γ,⟨U⟩,rfl⟩ := X.polar_axis hf g
    have e := ht U k.val 1
    rw [A.trivial_left (hk _ k.property),Circle.coe_one,one_pow,one_mul] at e
    rw [hp _ _ U,e,hs]
  refine ⟨⟨z,?_,?_,hn,hz⟩,hcomp⟩
  · exact (hcomp 1).trans (map_one X.gradeCharacter)
  intro g h
  change z (g*h) = z g * z h * (A.phase g h : ℂ)^2
  refine mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (hq (g*h))) ?_
  rw [hq,mul_assoc,X.square_multiplier hf A Q hk hm ht,mul_mul_mul_comm,hq,hq,mul_one]

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
