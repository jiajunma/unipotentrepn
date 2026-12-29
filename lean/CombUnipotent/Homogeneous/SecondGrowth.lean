import CombUnipotent.Homogeneous.SecondShape

/-! # All cases where the second descent is naive -/

noncomputable section
namespace BMSZ.Homogeneous
open BMSZ.Orbit SYD
open scoped Classical

variable {xs : DualPart} {F E : SYD} {b : Analysis.Kind} {n : ℕ} {q : Signs}
  (hg : Good b xs n) (hp : Partition (orthogonal b) xs) (hn : 2 ≤ xs.sum)
  (ht : Typed b F) (hf : HasShape F xs)
  (hq : q.1 + q.2 = n) (hd : sig F.tail ≤ q)

/-- A signed diagram over the induced complex orbit descending to F. -/
def SecondDiagram (b : Analysis.Kind) (xs : DualPart) (n : ℕ) (q : Signs) (F : SYD) : Prop :=
  ∃ Z, Typed b.dual Z ∧ HasShape Z (doubledOrbit b xs n) ∧
    sig Z = q + eqPair (kappa b xs.sum n) ∧ Descends Z F

include hg hp in
theorem second_naive (hc : orthogonal b = false ∨ quaternionic b) :
    xs.sum = (doubledOrbit b xs n).tail.sum := by
  apply (hg.doubled_good hp).naive
  simpa using hc

include hg hp hf hq hd in
theorem second_growth (hc : orthogonal b = false ∨ quaternionic b) :
    ∃ a, RowOK b.dual a ∧ base F + a = q + eqPair (kappa b xs.sum n) := by
  have h := second_deficit hp hf hq hd
  have hk := hg.kappa_eq
  rw [signed_base,signed_rows hf,hk]
  obtain ⟨h₁,h₂⟩ := hd
  by_cases he : quaternionic b
  · have hq' := hg.naive (Or.inr he)
    rw [ite_eq_left he]
    refine ⟨(0,0),ok_zero _,?_⟩
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at h ⊢ <;> omega
  have ho := hc.resolve_right he
  rw [ite_eq_right he,ite_eq_right (by simp [ho])]
  refine ⟨(q - sig F.tail) + eqPair (1 - (n - xs.tail.sum)),?_,?_⟩
  · cases b <;> simp [orthogonal,quaternionic,RowOK,oddFree,Analysis.Kind.dual] at ho he ⊢
  have := hg.extra
  ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,eqPair] <;> omega

include hg hp hn ht hf hq hd in
theorem above_naive (hc : orthogonal b = false ∨ quaternionic b) :
    SecondDiagram b xs n q F := by
  obtain ⟨a,ha,hs⟩ := second_growth hg hp hf hq hd hc
  have he := second_situation hg hp hn ht hf
  have ht' : Typed b.dual.dual F := by rwa [dual_dual]
  refine ⟨a :: F,⟨ha,ht'⟩,he.grow_shape ?_ (last_size hg hp hn hq) hs,?_,?_⟩
  · rw [hf.size hp.sorted,second_naive hg hp hc,Nat.sub_self]
  · rw [sig_cons,add_comm,hs]
  · exact (show CutTail (0,0) F (a :: F) from
      ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,(remove_zero F).symm⟩).descends

end BMSZ.Homogeneous
