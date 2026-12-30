import CombUnipotent.AC.HomAlong
import CombUnipotent.AC.HomMovement
import CombUnipotent.AC.HomMixedLetters
import CombUnipotent.AC.HomContract

/-! # An invariant contraction in the signed letters -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical
open MvPolynomial Howe Howe.JointTest
open Analysis.SectionTen.Moment Fock
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer

variable {κ ι η E : Type} [Fintype κ] [Fintype ι] [Fintype η]
  [DecidableEq κ] [dd : DecidableEq ι] [DecidableEq η]
  [AddCommGroup E] [Module ℂ E] {H : ClassicalSpace E}
  (b : Darboux H η) {e : κ × ι ≃ η} {σ : η → Bool} {s : ι → Bool}
  {A B : Matrix ι ι ℂ}

theorem paired_sum (he : Compatible e σ s) (ha : Respects s A) (hb : Respects s B)
    (hp : Aᵀ * B = 1) (hq : A * Bᵀ = 1) (a c : κ) (p : Poly η) :
    let U := Motion.apply (mix σ (along e A) (along e B))
    let W := JointTest.letters (polarize b σ)
    U (∑ i, W (b.e (e (a,i))) (W (b.f (e (c,i))) p)) =
      ∑ i, W (b.e (e (a,i))) (W (b.f (e (c,i))) (U p)) := by
  have heq : dd = fun i j ↦ Classical.propDecidable (i = j) := Subsingleton.elim _ _
  subst dd
  let U := Motion.apply (mix σ (along e A) (along e B))
  let W := JointTest.letters (polarize b σ)
  have ha' := along_blocks e he ha
  have hb' := along_blocks e he hb
  have hh := along_dual e hp
  have hz (i : ι) (q : Poly η) :
      U (W (b.e (e (a,i))) q) = ∑ j, A j i • W (b.e (e (a,j))) (U q) := by
    exact (letters b ha' hb' hh (e (a,i)) q).1.trans
      (along_apply e A a i (fun v ↦ W (b.e v) (U q)))
  have hd (i : ι) :
      U (W (b.f (e (c,i))) p) = ∑ j, B j i • W (b.f (e (c,j))) (U p) := by
    exact (letters b ha' hb' hh (e (c,i)) p).2.trans
      (along_apply e B c i (fun v ↦ W (b.f v) (U p)))
  dsimp only
  refine Eq.trans ?_ (dual_contraction A B hq
    (fun j k ↦ W (b.e (e (a,j))) (W (b.f (e (c,k))) (U p))))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change U (W (b.e (e (a,i))) (W (b.f (e (c,i))) p)) = _
  rw [hz,hd]
  simp only [map_sum,map_smul,Finset.smul_sum,smul_smul]

end BMSZ.AC.TypeA.HomCompact
