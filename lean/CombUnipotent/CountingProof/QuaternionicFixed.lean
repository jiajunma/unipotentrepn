import CombUnipotent.CountingProof.QuaternionicExtended
import CombUnipotent.Orbit.Algorithm

/-! # Fixed real forms and the two quaternionic double lifts -/

noncomputable section

namespace Quaternionic
open DualPart
open BMSZ.Orbit (SYD Signs)
open BMSZ.Orbit.SYD
open BMSZ.Analysis (Kind)

variable {dp xs : DualPart} {n m l : ℕ} {a b c d : Fin n → ℕ} {s : Kind} {E : SYD}

private theorem castC_sign (ha : a = c) (hb : b = d) (h : CStar a b = CStar c d)
    (t : CStar a b) : (Equiv.cast h t).sign = t.sign := by
  subst c d; rfl

private theorem castD_sign (hm : m = l) (ha : a = c) (hb : b = d)
    (h : DStar m a b = DStar l c d) (t : DStar m a b) :
    (Equiv.cast h t).signature = t.signature := by
  subst l c d; rfl

theorem reduceC_sign (h : OrbitInput dp .C) (t : ExtC dp) :
    (reduceC h t).sign = t.2.sign := by
  obtain ⟨⟨w,hw⟩,t⟩ := t
  have he := empty_C h hw t
  subst w
  unfold reduceC
  rw [Equiv.trans_apply]
  apply castC_sign
  · rw [(coordinates_C h).left]; funext i; simp [markedA]
  · rw [(coordinates_C h).right]; funext i; simp [markedB]

theorem reduceD_sign (h : OrbitInput dp .D) (t : ExtD dp) :
    (reduceD h t).signature = t.2.signature := by
  obtain ⟨⟨w,hw⟩,t⟩ := t
  have he := empty_D h hw t
  subst w
  unfold reduceD
  rw [Equiv.trans_apply]
  apply castD_sign (leading_D h ∅)
  · rw [(coordinates_D h).left]; funext i; simp [markedA]
  · rw [(coordinates_D h).right]; funext i; simp [markedB]

theorem fixed_C (h : OrbitInput dp .C) :
    Corresponds .Cstar (bvCols dp .C) (rowsOfC h) (fun t ↦ t.2.sign) := by
  have hh := full_C h
  rwa [show CStar.sign ∘ reduceC h = (fun t ↦ t.2.sign) by exact funext (reduceC_sign h)] at hh

theorem fixed_D (h : OrbitInput dp .D) :
    Corresponds .Dstar (bvCols dp .D) (rowsOfD h) (fun t ↦ t.2.signature) := by
  have hh := full_D h
  rwa [show DStar.signature ∘ reduceD h = (fun t ↦ t.2.signature) by
    exact funext (reduceD_sign h)] at hh

/-- Explicit fixed-form counts, with the signature taken on the original painted columns. -/
theorem count_C (h : OrbitInput dp .C) (z : Signs) :
    Nat.card {t : ExtC dp // t.2.sign = z} = Nat.card (Fibre .Cstar (bvCols dp .C) z) :=
  (fixed_C h).prop_10_15 z

theorem count_D (h : OrbitInput dp .D) (z : Signs) :
    Nat.card {t : ExtD dp // t.2.signature = z} = Nat.card (Fibre .Dstar (bvCols dp .D) z) :=
  (fixed_D h).prop_10_15 z

/-- In the quaternionic range, the exact test used by Proposition 10.5
recovers the whole signed diagram from the tail and target signature. -/
theorem naive_recover (ht : Typed s E) (z : Signs) (he : sig E = z) :
    viaNaive s E.tail z basis = basis E := by
  have hh : base E.tail + hd E = z := by
    rw [add_comm,← sig_cons,(fc_sig_congr (point_pad E)).2,he]
  rw [naive_add hh ht.head,basis_iff]
  exact point_pad E

theorem situation (hp : BMSZ.Orbit.Partition (BMSZ.Orbit.orthogonal s) xs)
    (hq : BMSZ.Orbit.quaternionic s) (ht : Typed s E) (he : HasShape E xs) :
    Situation s xs E.tail ∧ xs.sum % 2 = 0 := by
  have h₁ := (shape_step.mp he).2
  have hd := h₁.size hp.sorted.pairwise.tail.sortedGE
  refine ⟨⟨hp,ht.tail,⟨.inl hd,by rw [ite_eq_left hq]; exact hd⟩,?_⟩,?_⟩
  · rw [hd,momentDescent,Nat.sub_self,addFirst_zero]
    exact h₁
  · have hr := ht.signature
    rw [← he.size hp.sorted,← sig_total]
    cases s <;> simp [BMSZ.Orbit.RowOK,BMSZ.Orbit.oddFree,BMSZ.Orbit.quaternionic,
      BMSZ.Orbit.bothEven] at hq hr <;> omega

theorem double_C (h : OrbitInput dp .C) (t : ExtC dp) :
    let E := (rowsOfC h t).tail
    let N := (bvCols dp .C).sum
    let k := BMSZ.Orbit.kappa .Cstar N (cols E).sum
    (∑ p ∈ signatures .Cstar N, twiceNaive .Cstar E p (sig E + eqPair k)) =
      inductionMap .Dstar k (basis E) := by
  obtain ⟨ht,he⟩ := (fixed_C h).valid t
  obtain ⟨hs,hp⟩ := situation (s := .Cstar) (BMSZ.Orbit.partition_bv h) rfl ht he
  dsimp only
  rw [inductionMap_basis]; exact prop_10_5_d hs hp

theorem double_D (h : OrbitInput dp .D) (t : ExtD dp) :
    let E := (rowsOfD h t).tail
    let N := (bvCols dp .D).sum
    let k := BMSZ.Orbit.kappa .Dstar N (cols E).sum
    twiceNaive .Dstar E (eqPair (N/2)) (sig E + eqPair k) =
      inductionMap .Cstar k (basis E) := by
  obtain ⟨ht,he⟩ := (fixed_D h).valid t
  obtain ⟨hs,hp⟩ := situation (s := .Dstar) (BMSZ.Orbit.partition_bv h) rfl ht he
  dsimp only
  rw [inductionMap_basis]; exact prop_10_5_c hs hp

end Quaternionic
