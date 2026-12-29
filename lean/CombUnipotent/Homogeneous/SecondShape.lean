import CombUnipotent.Homogeneous.ConsecutiveIncidence
import CombUnipotent.Orbit.Nonvanishing

/-! # Signed shapes at the second descent in Lemma 10.4 -/

noncomputable section
namespace BMSZ.Homogeneous
open BMSZ.Orbit SYD
open scoped Classical

variable {xs : DualPart} {F E : SYD} {b : Analysis.Kind} {n : ℕ} {q : Signs}
  (hg : Good b xs n) (hp : Partition (orthogonal b) xs) (hn : 2 ≤ xs.sum)
  (ht : Typed b F) (hf : HasShape F xs)
  (hq : q.1 + q.2 = n) (hd : sig F.tail ≤ q)

theorem signed_rows (hf : HasShape F xs) : rows F = first xs := by
  rw [← first_cols]
  exact hf 0

theorem signed_tail (hf : HasShape F xs) : HasShape F.tail xs.tail := by
  intro i
  rw [← tail_cols,← get_tail,hf,← get_tail]

theorem signed_base (F : SYD) : base F = sig F.tail + eqPair (rows F) := by
  cases F with
  | nil => rfl
  | cons a F => rw [base_cons,List.tail_cons,rows,add_assoc (rows F),add_comm (rows F)]

include hp hf hq hd in
theorem second_deficit : (q - sig F.tail).1 + (q - sig F.tail).2 = n - xs.tail.sum := by
  have h := (sig_total F.tail).trans ((signed_tail hf).size hp.sorted.pairwise.tail.sortedGE)
  obtain ⟨h₁,h₂⟩ := hd
  simp only [Prod.fst_sub,Prod.snd_sub]
  omega

include hg hp hn ht hf in
theorem second_situation : Situation b.dual (doubledOrbit b xs n) F := by
  have hs := hf.size hp.sorted
  refine ⟨(hg.induced hp hn).valid,by rwa [dual_dual],by rw [hs]; exact hg.doubled_good hp,?_⟩
  intro i
  rw [hs,hg.doubled_descent hp,getD_pad,hf]

include hg hp hn hq in
theorem last_size :
    let z := q + eqPair (kappa b xs.sum n)
    z.1 + z.2 = (doubledOrbit b xs n).sum := by
  rw [hg.doubled_size hp hn]
  simp only [eqPair,Prod.fst_add,Prod.snd_add]
  omega

end BMSZ.Homogeneous
