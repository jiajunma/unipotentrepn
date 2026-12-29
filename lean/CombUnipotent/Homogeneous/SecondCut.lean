import CombUnipotent.Homogeneous.SecondGrowth

/-! # The one-row cut at the ordinary orthogonal intermediate group -/

noncomputable section
namespace BMSZ.Homogeneous
open BMSZ.Orbit SYD
open scoped Classical

variable {xs : DualPart} {F E : SYD} {b : Analysis.Kind} {n : ℕ} {q : Signs}
  (hg : Good b xs n) (hp : Partition (orthogonal b) xs) (hn : 2 ≤ xs.sum)
  (ht : Typed b F) (hf : HasShape F xs)
  (hq : q.1 + q.2 = n) (hd : sig F.tail ≤ q)

variable (ho : orthogonal b) (hr : ¬ quaternionic b)

include hg hf ho hr in
theorem remove_one : ∃ a : Signs, a ≤ SYD.hd F ∧ a.1 + a.2 = 1 := by
  have hu := hg.ortho hr ho
  have h₁ := signed_rows hf
  have h₂ := signed_rows (signed_tail hf)
  rw [first_tail] at h₂
  have h := rows_split F
  by_cases k : 0 < (SYD.hd F).1
  · exact ⟨(1,0),⟨k,Nat.zero_le _⟩,rfl⟩
  exact ⟨(0,1),⟨Nat.zero_le _,show 1 ≤ (SYD.hd F).2 by omega⟩,rfl⟩

include hg hp ho hr in
theorem second_extra : xs.sum - (doubledOrbit b xs n).tail.sum = 1 := by
  have hu := hg.ortho hr ho
  have hh := sum_second xs
  rw [hg.doubled_formula hp,doubleHead,ite_eq_right hr,ite_eq_left ho,Triple.cols,
    List.tail_cons,List.sum_cons,List.sum_cons]
  dsimp
  omega

include hg hp hn ht hf hq hd ho hr in
theorem above_cut : SecondDiagram b xs n q F := by
  obtain ⟨a,ha,h1⟩ := remove_one hg hf ho hr
  have hh := (second_situation hg hp hn ht hf).cut_shape
    (by rw [hf.size hp.sorted,second_extra hg hp ho hr]) ha h1
  have ht' : Typed b.dual.dual (remove F a) := by
    rw [dual_dual,remove,Typed]
    exact ⟨by cases b <;> simp [orthogonal,quaternionic,RowOK,oddFree] at ho hr ⊢,ht.tail⟩
  refine ⟨(0,0)::remove F a,⟨ok_zero _,ht'⟩,hh,?_,
    (show CutTail a F ((0,0)::remove F a) from ⟨ha,rfl⟩).descends⟩
  have hsig : sig F.tail = q := by
    have h := second_deficit hp hf hq hd
    have := hg.naive (Or.inl ho)
    obtain ⟨_,_⟩ := hd
    simp only [Prod.fst_sub,Prod.snd_sub] at h
    ext <;> omega
  have he : rows (remove F a) = first xs - 1 := by
    have := remove_rows ha
    have := signed_rows hf
    omega
  rw [sig_cons,show ((0,0):Signs) = 0 from rfl,zero_add,signed_base,he,hg.kappa_eq,
    ite_eq_right hr,ite_eq_left ho]
  exact congrArg (· + eqPair (first xs - 1)) hsig

end BMSZ.Homogeneous
