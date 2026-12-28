import CombUnipotent.Theory.SiegelGeneratorReal
import CombUnipotent.Theory.SiegelGeneratorTrace

/-! # Compact columns, multiplication and real tangent curves -/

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

/-- A compact group coordinate in a unitary weight basis. The curve
for a real compact generator differentiates both the given section
and the entries of the matrix coordinate. -/
structure Chart (S : ScalarSection u ψ L) (Q : Form ι b) (n : ℕ) where
  rank : Fintype.card ι = if b then 2*n else 2*n+1
  orthonormal : Q.Jᴴ = Q.T
  Z : R.native.K → Matrix ι ι ℂ
  compatible : ∀ a, Q.sharp (Z a) = (Z a)ᴴ
  unitary : ∀ a, (Z a)ᴴ * Z a = 1
  D : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ L.X
  M : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ L.X
  scalar : ∀ T v a, S.compact (M T v) a = Q.coordinate (Z a) T * S.compact v a
  tangent : ∀ X, Q.sharp X = Xᴴ → Q.sharp X = -X →
    ∃ p : ℝ → R.native.K, p 0 = 1 ∧
      (∀ a i j, HasDerivAt (fun t ↦ Z (a * p t) i j) ((Z a * X) i j) 0) ∧
      ∀ a v, HasDerivAt (fun t ↦ S.compact v (a * p t)) (S.compact (D X v) a) 0

namespace Chart
variable (G : Chart S Q n)

theorem real_product (X B) (h : Q.sharp X = Xᴴ) (hs : Q.sharp X = -X) :
    G.D X * G.M B = G.M B * G.D X - G.M (B * X) := by
  obtain ⟨p,hp,hz,hd⟩ := G.tangent X h hs
  apply LinearMap.ext
  intro v
  apply S.inj
  ext1 a
  have he := (Q.tangent (Z := fun t ↦ G.Z (a * p t)) (hz a) B).mul (hd a v)
  rw [Q.rotation _ _ _ hs,hp,mul_one] at he
  have hf := hd a (G.M B v)
  simp only [G.scalar] at hf
  simp only [mul_apply_eq_comp,LinearMap.sub_apply,map_sub,sub_apply,G.scalar,hf.unique he]
  ring

theorem product (X B) (h : Q.sharp X = -X) :
    G.D X * G.M B = G.M B * G.D X - G.M (B * X) := by
  obtain ⟨Y,W,hy,hw,he,hs⟩ := Q.decompose G.orthonormal X
  simp only [he,map_add,map_smul,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,
    G.real_product Y B hy (hs h).1,G.real_product W B hw (hs h).2]
  rw [smul_sub]
  abel

def calculus : Calculus Q L.X where
  D := G.D
  M := G.M
  product := fun _ _ B ↦ G.product _ B (Q.skew _ _)

end Chart

end BMSZ.Theory.SiegelGenerator
