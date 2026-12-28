import CombUnipotent.Theory.SiegelGeneratorFirst

/-! # Parity of compact differentiation and multiplication -/

noncomputable section

namespace BMSZ.Theory.SiegelGenerator
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

namespace Chart
variable (G : Chart S Q n)

variable {χ : R.native.K →* ℂ} (C : Components L χ)

/-- In the disconnected model the grading sends a matrix to its
negative. In the connected model the second summand is absent. -/
def Branch : Prop :=
  C.swap = 0 ∨ ∃ k : R.native.K, (∀ a, k * a = a * k) ∧
    (∀ v a, S.compact (C.swap v) a = S.compact v (a*k)) ∧ ∀ a, G.Z (a*k) = -G.Z a

variable {C}

theorem odd (h : G.Branch C) (T v) : G.M T (C.swap v) = -C.swap (G.M T v) := by
  rcases h with he|⟨k,_,he,hn⟩
  · rw [he,LinearMap.zero_apply,LinearMap.zero_apply,map_zero,neg_zero]
  apply S.inj
  ext1 a
  rw [G.scalar,he,map_neg,neg_apply,he,G.scalar,hn,Form.coordinate,Form.coordinate,
    map_neg,neg_mul,Matrix.trace_neg,neg_mul,neg_neg]

theorem real_even (h : G.Branch C) (X) (hx : Q.sharp X = Xᴴ) (hy : Q.sharp X = -X)
    (v) : G.D X (C.swap v) = C.swap (G.D X v) := by
  rcases h with he|⟨k,hk,he,_⟩
  · rw [he,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  obtain ⟨p,_,_,hd⟩ := G.tangent X hx hy
  apply S.inj
  ext1 a
  have hh := hd a (C.swap v)
  have ht (t : ℝ) : S.compact (C.swap v) (a*p t) = S.compact v (a*k*p t) := by
    rw [he,mul_assoc,mul_assoc,hk]
  simp only [ht] at hh
  rw [he]
  exact hh.unique (hd _ v)

theorem even (h : G.Branch C) (i j : ι) (v) :
    G.D (Q.root i j) (C.swap v) = C.swap (G.D (Q.root i j) v) := by
  obtain ⟨X,Y,hx,hy,he,hs⟩ := Q.decompose G.orthonormal (Q.root i j)
  obtain ⟨h₁,h₂⟩ := hs (Q.skew i j)
  rw [he,map_add,map_smul,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,G.real_even h X hx h₁,G.real_even h Y hy h₂,map_add,map_smul]

theorem invariant (h : G.Branch C) (v) :
    G.calculus.casimir (C.swap v) = C.swap (G.calculus.casimir v) := by
  simp only [Calculus.casimir,Calculus.total,calculus,LinearMap.smul_apply,LinearMap.sum_apply,
    mul_apply_eq_comp,G.even h,map_sum,map_smul]

def operators (d : G.Derivatives) (h : G.Branch C) : Operators C b where
  C := G.calculus.casimir
  ops := Set.range G.M
  even := G.invariant h
  odd := by rintro _ ⟨T,rfl⟩ v; exact G.odd h T v
  commutator := by
    rintro _ ⟨T,rfl⟩ V _ v hv
    exact G.first d T V v hv

end Chart

end BMSZ.Theory.SiegelGenerator
