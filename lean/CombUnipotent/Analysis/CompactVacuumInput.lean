import CombUnipotent.Analysis.CompactVacuumLift

/-! # Compact oscillator normalization from the Weil action on reflections and rank zero -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}

variable {l : ℕ} [TopologicalSpace H] [TopologicalSpace G]
  {B : Oscillator (H × G) l} (D : DualPair A X B)
  {h h' : H} {g g' : G}


namespace Fock
open Inactive

/-- In some orthogonal symplectic frame the operator is the ordinary
pullback by an orthogonal linear change of position variables. -/
def Pullback (T : Implementer l) : Prop :=
  ∃ R : Implementer l, R.UnitaryFrame ∧ ∃ U : Coord l ≃ₗ[ℝ] Coord l,
    (∀ x, ∑ i, U x i ^ 2 = ∑ i, x i ^ 2) ∧
    ∀ v x, R.op (T.op v) x = R.op v (U x)

theorem Pullback.fixed {T : Implementer l} (p : Pullback T) :
    T.op (Vacuum.vector l) = Vacuum.vector l := by
  obtain ⟨R,hr,U,hU,h⟩ := p
  obtain ⟨z,_,hz⟩ := R.vacuum hr
  apply R.op.injective
  ext x
  rw [h,hz,smul_apply,smul_apply,Vacuum.vector_apply,Vacuum.vector_apply]
  unfold Vacuum.exponent
  rw [hU]

def ReflectionLift (A : Defining S t) (T : H → Implementer l) : Prop :=
  A.space.ε = 1 → ∀ (u : ℂ), u = 1 ∨ u = -1 →
    (∃ x, RealUnit A.space u x) →
      ∃ y, RealUnit A.space u y ∧ ∃ k ∈ Kernel.compact A.data.rep,
        (∀ v, (A.data.rep k).val v = phaseLine A.space y (-1) v) ∧ Pullback (T k)

/-- The zero-dimensional oscillator sees the parity of the other space. -/
def ZeroLift (A : Defining S t) (T : H → Implementer l) (n : ℕ) : Prop :=
  S.p = 0 → S.kind = .M → ∀ z, A.data.rep z = 1 → z ≠ 1 →
    ∀ v, (T z).op v = ((-1:ℂ)^n) • v

omit [TopologicalSpace H] in
theorem reflection_components (T : H → Implementer l) (f : H → ℂ)
    (he : ∀ k, f k = pairing ((T k).op (Vacuum.vector l)) (Vacuum.vector l))
    (h : ReflectionLift A T) : Components A f := by
  intro hc u hu hx
  obtain ⟨y,hy,k,hk,h',hp⟩ := h hc u hu hx
  exact ⟨y,hy,k,hk,h',by rw [he,hp.fixed,Heisenberg.unit]⟩

omit [TopologicalSpace H] in
theorem zero_components (V : H → Implementer l) (f : H → ℂ)
    (he : ∀ k, f k = pairing ((V k).op (Vacuum.vector l)) (Vacuum.vector l))
    (h : ZeroLift A V T.dim) (e : ℤ) (hs : S.kind = .M → e % 2 = (T.dim:ℤ) % 2) :
    AtZero A f e := by
  intro hz hm z h₀ h₁
  rw [he,h hz hm z h₀ h₁,pairing_wave,map_smul,inner_smul_right,← pairing_wave,Heisenberg.unit,
    mul_one,← zpow_natCast]
  have hh := hs hm
  by_cases he : e % 2 = 1
  · rw [odd_minus_one _ (hh ▸ he),odd_minus_one _ he]
  rw [even_minus_one _ (by omega),even_minus_one _ (by omega)]

structure OscillatorInput (D : DualPair A X B) : Prop extends Weyl D where
  firstReflection : ReflectionLift A (fun h ↦ B.atPoint (h,1))
  lastReflection : ReflectionLift X (fun g ↦ B.atPoint (1,g))
  firstZero : ZeroLift A (fun h ↦ B.atPoint (h,1)) T.dim
  lastZero : ZeroLift X (fun g ↦ B.atPoint (1,g)) S.dim

variable {D}
theorem OscillatorInput.data (I : OscillatorInput D) (p : Standard A) (q : Standard X) :
    Data D where
  square k r hk hr := I.toWeyl.square p q (h:=k) (g:=r) hk hr
  first := reflection_components _ _ (fun _ ↦ Oscillator.vacuum_eq _ _) I.firstReflection
  last := reflection_components _ _ (fun _ ↦ Oscillator.vacuum_eq _ _) I.lastReflection
  zeroFirst := zero_components (T := T) _ _ (fun _ ↦ Oscillator.vacuum_eq _ _) I.firstZero _
    (fun h ↦ by simp only [exponent,h,imbalance,Signature.dim]; omega)
  zeroLast := zero_components (T := S) _ _ (fun _ ↦ Oscillator.vacuum_eq _ _) I.lastZero _
    (fun h ↦ by simp only [exponent,h,imbalance,Signature.dim]; omega)

theorem OscillatorInput.normalized (I : OscillatorInput D) (p : Standard A) (q : Standard X)
    (ht : Matching S T) : Normalized B p.line q.line :=
  (I.data p q).normalized p q ht p.line q.line

end Fock
end BMSZ.Analysis.Symplectic.Two
