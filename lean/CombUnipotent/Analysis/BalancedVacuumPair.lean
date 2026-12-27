import CombUnipotent.Analysis.BalancedVacuumCompact
import CombUnipotent.Analysis.BalancedVacuumGeometry

/-! # Balanced oscillator pairs in both quaternionic directions -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Oscillator

variable {l : ℕ} {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {hd : C.IsHoweDual D}
  (R : C.MatrixModel G) (S : D.MatrixModel H) {A : Oscillator (G × H) l}

/-- One compact factor suffices. The middle path comes from the two
positive Gram operators, independently of a choice of Weyl chamber. -/
def CompactGenerators.balanced
    (T : A.CompactGenerators (R.compact.prod S.compact) hd)
    (hC : C.gradingSignature.1 = C.gradingSignature.2)
    (hD : D.gradingSignature.1 = D.gradingSignature.2) : A.Balanced where
  U := R.compact.prod S.compact
  L := ⟨(R.L,S.L),R.L.property,S.L.property⟩
  fixed := T.fixed hC hD
  radial g := by
    obtain ⟨k,b,hg,h₀,hi,_,hc⟩ := R.radial g.1
    obtain ⟨k',b',hh,h₀',hi',_,hc'⟩ := S.radial g.2
    refine ⟨⟨(k,k'),k.property,k'.property⟩,1,fun t ↦ (b t,b' t),?_,Prod.ext h₀ h₀',
      Prod.ext (hi 1) (hi' 1),hc.prodMk hc'⟩
    rw [Subgroup.coe_one, mul_one]
    exact Prod.ext hg hh

open BMSZ.ClassicalSpace in
def quaternionic_CD {p n : ℕ} (R : (quaternionicSymplectic p p).MatrixModel G)
    (S : (quaternionicOrthogonal n).MatrixModel H)
    (T : A.CompactGenerators (R.compact.prod S.compact) (quaternionic_dual p p n)) :
    A.Balanced :=
  T.balanced R S (quaternionic_balanced p n).1 (quaternionic_balanced p n).2

open BMSZ.ClassicalSpace in
def quaternionic_DC {p n : ℕ} (R : (quaternionicOrthogonal n).MatrixModel G)
    (S : (quaternionicSymplectic p p).MatrixModel H)
    (T : A.CompactGenerators (R.compact.prod S.compact) (quaternionic_dual p p n).symm) :
    A.Balanced :=
  T.balanced R S (quaternionic_balanced p n).2 (quaternionic_balanced p n).1

theorem CompactGenerators.value
    (T : A.CompactGenerators (R.compact.prod S.compact) hd)
    (hC : C.gradingSignature.1 = C.gradingSignature.2)
    (hD : D.gradingSignature.1 = D.gradingSignature.2)
    {K : Type*} [TopologicalSpace K] {n m c z z' : ℕ}
    {t : G × H → Coord n} {r : G × H → Coord m}
    (F : CartanFrames K A c z z' t r) (g : G × H) :
    A.vacuum g = (Vacuum.coefficient c z z' (t g) (r g) : ℂ) :=
  F.positive (T.balanced R S hC hD) g

end BMSZ.Analysis.Heisenberg.Oscillator
