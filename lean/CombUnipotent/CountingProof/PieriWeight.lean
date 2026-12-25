import CombUnipotent.CountingProof.Pieri

/-! # Sizes of the four Pieri strips and the signature in (2.17) -/

namespace BMSZ.Counting.Pieri
open LayerCuts Orbit

variable {P Q : YoungDiagram} {D : PaintedYoungDiagram} {γ : RootType}

def Chain.size (T : Chain P) : DRCSymbol → ℕ
  | .dot => T.dot.card
  | .s => T.s.card - T.dot.card
  | .r => T.r.card - T.s.card
  | .c => T.c.card - T.r.card
  | .d => P.card - T.c.card

private theorem difference (h : D.layerMonotone) (k : ℕ) (x : DRCSymbol)
    (hx : ∀ y : DRCSymbol, (y.layerOrd ≤ k + 1 ∧ ¬ y.layerOrd ≤ k) ↔ y = x) :
    (Cuts.layer D h (k+1)).card - (Cuts.layer D h k).card = D.countSym x := by
  have hs : (Cuts.layer D h k).cells ⊆ (Cuts.layer D h (k+1)).cells := by
    intro a ha
    obtain ⟨ha,hk⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha,Nat.le.step hk⟩
  rw [YoungDiagram.card,YoungDiagram.card,← Finset.card_sdiff_of_subset hs,
    PaintedYoungDiagram.countSym]
  congr 1
  ext a
  simp only [Cuts.layer,Finset.mem_sdiff,Finset.mem_filter]
  have := hx (D.paint a.1 a.2)
  tauto

private theorem all (h : D.layerMonotone) : Cuts.layer D h 4 = D.shape := by
  apply YoungDiagram.ext
  ext a
  have ht : (D.paint a.1 a.2).layerOrd ≤ 4 := by cases D.paint a.1 a.2 <;> decide
  simp only [Cuts.layer,Finset.mem_filter,ht,and_true]

theorem size_read (T : Chain D.shape) (h : D.layerMonotone)
    (he : T.read = Cuts.read D h) : T.size = D.countSym := by
  have hd : T.dot = Cuts.layer D h 0 := Chain.col_inj (congrArg Cuts.z he)
  have hs : T.s = Cuts.layer D h 1 := Chain.col_inj (congrArg Cuts.t he)
  have hr : T.r = Cuts.layer D h 2 := Chain.col_inj (congrArg Cuts.r he)
  have hc : T.c = Cuts.layer D h 3 := Chain.col_inj (congrArg Cuts.c he)
  funext x
  cases x with
  | dot =>
    rw [Chain.size,hd,YoungDiagram.card,PaintedYoungDiagram.countSym]
    congr 1
    ext a
    simp only [Cuts.layer,Finset.mem_filter]
    cases D.paint a.1 a.2 <;> simp [DRCSymbol.layerOrd]
  | s =>
    rw [Chain.size,hs,hd]
    exact difference h 0 .s (by intro y; cases y <;> decide)
  | r =>
    rw [Chain.size,hr,hs]
    exact difference h 1 .r (by intro y; cases y <;> decide)
  | c =>
    rw [Chain.size,hc,hr]
    exact difference h 2 .c (by intro y; cases y <;> decide)
  | d =>
    rw [Chain.size,hc]
    have ht := difference h 3 .d (by intro y; cases y <;> decide)
    rw [all h] at ht
    exact ht

def Path.amount {f g : DRCSymbol → Prop} (T : Path P Q f g) (x : DRCSymbol) :=
  T.left.size x + T.right.size x

theorem amount_eq (a : PBPSet γ P Q) (x : DRCSymbol) :
    (ordinaryEquiv γ P Q a).amount x = a.val.P.countSym x + a.val.Q.countSym x := by
  rcases a with ⟨a,rfl,rfl,rfl⟩
  let t : Table a.γ a.P.shape a.Q.shape := encode ⟨a,rfl,rfl,rfl⟩
  have hp := size_read (fromTable t).left a.mono_P (Build.read_chain t.validP)
  have hq := size_read (fromTable t).right a.mono_Q (Build.read_chain t.validQ)
  exact congrArg₂ Nat.add (congrFun hp x) (congrFun hq x)

def signature (t : Ordinary γ P Q) : Signs :=
  let d := t.amount .dot + t.amount .c + t.amount .d
  if γ = .C ∨ γ = .M then
    let n := d + t.amount .s + t.amount .r
    (n,n)
  else
    (d + 2 * t.amount .r + (if γ = .Bplus then 1 else 0),
     d + 2 * t.amount .s + (if γ = .Bminus then 1 else 0))

theorem signature_eq (a : PBPSet γ P Q) : signature (ordinaryEquiv γ P Q a) = a.val.signature := by
  simp only [signature,amount_eq,PBP.signature,a.prop.1]
  cases γ <;> simp <;> omega

def fixed (γ : RootType) (P Q : YoungDiagram) (z : Signs) :
    {a : PBPSet γ P Q // a.val.signature = z} ≃ {t : Ordinary γ P Q // signature t = z} :=
  (ordinaryEquiv γ P Q).subtypeEquiv fun a ↦ by rw [signature_eq]

end BMSZ.Counting.Pieri
