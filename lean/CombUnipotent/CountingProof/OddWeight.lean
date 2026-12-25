import CombUnipotent.CountingProof.OddReduction

/-! # Signature preservation at every odd-pair exchange -/

namespace DualPart.OddSwap

open LayerCuts Finset

variable {p q p' q' : ℕ → ℕ} {P Q P' Q' : YoungDiagram}
  {A : Chain} {k X Y N : ℕ}

private theorem sum_three {M : Type*} [AddCommMonoid M] {f g : ℕ → M} (hn : k+3 ≤ N)
    (hf : ∀ j, j ≠ k → j ≠ k+1 → j ≠ k+2 → f j = g j)
    (hs : f k + f (k+1) + f (k+2) = g k + g (k+1) + g (k+2)) :
    ∑ j ∈ range N, f j = ∑ j ∈ range N, g j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sum_range_add f,sum_range_add g]
  apply congrArg₂ (· + ·)
  · have he : ∑ j ∈ range k, f j = ∑ j ∈ range k, g j := by
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      exact hf j (by omega) (by omega) (by omega)
    rw [sum_range_succ f (k+2),sum_range_succ g (k+2),sum_range_succ f (k+1),
      sum_range_succ g (k+1),sum_range_succ f k,sum_range_succ g k, he]
    simpa only [add_assoc] using congrArg ((∑ j ∈ range k, g j) + ·) hs
  · exact sum_congr rfl fun j _ ↦ hf _ (by omega) (by omega) (by omega)

theorem Exchange.mass (r : Exchange p q p' q' k X Y) (hn : k+3 ≤ N) :
    ∑ j ∈ range N, (p j + q j) = ∑ j ∈ range N, (p' j + q' j) := by
  apply sum_three hn
  · intro j h₀ h₁ _
    rw [r.left j h₁,r.right j h₀]
  · rw [r.left k (by omega),r.left (k+2) (by omega),r.right (k+1) (by omega),
      r.right (k+2) (by omega),r.srcP,r.srcQ,r.dstP,r.dstQ]
    omega

def Chain.balance (A : Chain) (q : ℕ → ℕ) (j : ℕ) : ℤ :=
  (A.r j : ℤ) + q j - 2*A.t j

theorem Chain.weight (a : Chain.Diagrams P Q) :
    (Chain.toTable a).weight N = ∑ j ∈ range N, a.val.balance Q.colLen j := by
  apply sum_congr rfl
  intro j _
  simp only [toTable,cuts,Cuts.delta,balance]
  ring

theorem Exchange.balance (r : Exchange p q p' q' k X Y) (h : A.Valid p q) (hn : k+3 ≤ N) :
    ∑ j ∈ range N, A.balance q j = ∑ j ∈ range N, (r.erase A).balance q' j := by
  apply sum_three hn
  · intro j h₀ h₁ h₂
    simp [Chain.balance,erase,Chain.patch,h₀,h₁,h₂,r.right _ h₀]
  · have he := Window.weight_erase r.lt (r.small_src h) (Chain.fits_window h r.srcP r.srcQ)
    let W := (A.window k).erase X Y (A.edge q k)
    change W.weight X = (A.window k).weight Y at he
    change A.balance q k + A.balance q (k+1) + A.balance q (k+2) =
      (A.patch k W).balance q' k + (A.patch k W).balance q' (k+1) +
        (A.patch k W).balance q' (k+2)
    simp only [Window.weight,Inner.weight,Chain.window] at he
    simp [Chain.balance,Chain.patch,r.right (k+1) (by omega),r.right (k+2) (by omega),
      r.srcQ,r.dstQ]
    omega

theorem Exchange.signature (r : Exchange P.colLen Q.colLen P'.colLen Q'.colLen k X Y)
    (τ : PBPSet .D P Q) : (r.equivD τ).val.signature = τ.val.signature := by
  let N := P.rowLen 0 + Q.rowLen 0 + P'.rowLen 0 + Q'.rowLen 0 + k + 3
  have hk : k+3 ≤ N := by unfold N; omega
  have hp : P.rowLen 0 ≤ N := by unfold N; omega
  have hq : Q.rowLen 0 ≤ N := by unfold N; omega
  have hp' : P'.rowLen 0 ≤ N := by unfold N; omega
  have hq' : Q'.rowLen 0 ≤ N := by unfold N; omega
  symm
  apply signature_of_weight τ (r.equivD τ) hp hq hp' hq'
  · rw [card_cols _ hp,card_cols _ hq,card_cols _ hp',card_cols _ hq',
      ← sum_add_distrib,← sum_add_distrib]
    exact r.mass hk
  · have hu : ∀ {U V : YoungDiagram} (t : PBPSet .D U V),
        (encode t).weight N = ∑ j ∈ range N, ((Chain.dEquiv U V t).val.balance V.colLen j) := by
      intro U V t
      have he : Chain.toTable (Chain.dEquiv U V t) = encode t := by
        obtain ⟨hl,hz,ht,hr,hc⟩ := Chain.format (encode t)
        exact Table.ext (Cuts.ext hl.symm rfl rfl rfl) (Cuts.ext hz.symm ht.symm hr.symm hc.symm)
      exact (congrArg (fun T ↦ T.weight N) he.symm).trans (Chain.weight _)
    rw [hu,hu]
    have he : Chain.dEquiv P' Q' (r.equivD τ) = r.onD (Chain.dEquiv P Q τ) :=
      Equiv.apply_symm_apply _ _
    rw [he]
    exact r.balance (Chain.dEquiv P Q τ).property hk

end DualPart.OddSwap

namespace DualPart

variable {dp : DualPart} {w : PPSet}

theorem pairShiftD_signature (hg : GoodParity dp .D) (hw : w ∈ selections dp .D)
    (τ : Paintings dp .D w) : (pairShiftD hg hw τ).val.signature = τ.val.signature :=
  reduceSelection_preserves _ PBP.signature
    (fun {_} hs {_} hk t ↦ (OddSwap.exchangeD hg hs hk).signature t) hw τ

theorem prop_10_2_D (hg : GoodParity dp .D) (hw : w ∈ selections dp .D) (pq : ℕ × ℕ) :
    cardAtSignature dp .D w pq = cardAtSignature dp .D ∅ pq :=
  cardAtSignature_of_equiv (pairShiftD hg hw) (pairShiftD_signature hg hw) pq

end DualPart
