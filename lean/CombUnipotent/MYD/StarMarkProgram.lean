import CombUnipotent.MYD.StarMarkLift

/-! # Quaternionic marked lifts and the recursive painting algorithm -/

namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS

/-- Recover the full marked term from its tail and its real form. -/
theorem starLift_tail {s : Kind} {E : ILS} {z : Signs}
    (hq : quaternionic s) (ht : Typed s E) (hz : sig E.unmark = z) :
    starLift s z (generator E.tail) = generator E := by
  rw [starLift_generator, show ILS.unmark E.tail = E.unmark.tail by cases E <;> rfl,
    Quaternionic.naive_recover ht.signed z hz, putMarks_basis, ht.star_positive hq]

end BMSZ.Orbit.MYD

namespace Quaternionic
open DualPart BMSZ.Orbit BMSZ.Orbit.MYD
open BMSZ.Orbit.SYD (sig unmark_sig intPair basis)
open ILS (MarkedCycle)
variable {n m : ℕ} {a b : Fin n → ℕ} {dp : DualPart}

theorem rowsC_typed (a b r : Fin n → ℕ) : Typed .Cstar (rowsC a b r) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    let d := a 0 - first (drop b)
    change Typed .Cstar (intPair (2 * r 0,2 * (b 0 - a 0 - r 0)) ::
      intPair (d,d) :: rowsC (drop a) (drop b) (drop r))
    exact ⟨(allowed_int .Cstar _).mpr (by simp [RowOK,oddFree,quaternionic,bothEven]),
      (allowed_int .Dstar _).mpr rfl,ih _ _ _⟩

theorem CStar.diagram_typed (τ : CStar a b) : Typed .Cstar τ.diagram :=
  rowsC_typed a b _

theorem DStar.diagram_typed (τ : DStar m a b) : Typed .Dstar τ.diagram :=
  ⟨(allowed_int .Dstar (m - first b,m - first b)).mpr rfl,rowsC_typed a b _⟩

/-- The C* step of the original algorithm agrees with the integral operator. -/
theorem liftC_linear {a b : Fin (n + 1) → ℕ} (hs : Separated a b) (τ : CStar a b) :
    starLift .Cstar τ.sign (generator (descentC hs τ).diagram) =
      generator (liftC τ.p τ.q (descentC hs τ).diagram) := by
  rw [liftC_diagram]
  have he := τ.diagram_sign hs
  rw [unmark_sig,Prod.mk.injEq] at he
  have hr := starLift_tail (s := .Cstar) (z := τ.sign) rfl τ.diagram_typed
    (Prod.ext (Int.ofNat_inj.mp he.1) (Int.ofNat_inj.mp he.2))
  rwa [show τ.diagram.tail = (descentC hs τ).diagram by
    rw [augment_CStar hs, ILS.augment,List.tail_cons]] at hr

/-- Likewise for D*, including the terminal equal pair. -/
theorem liftD_linear (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i)
    (τ : DStar m a b) :
    starLift .Dstar τ.signature (generator (descentD hs hl τ).diagram) =
      generator (liftD m b (descentD hs hl τ).diagram) := by
  rw [liftD_diagram]
  have he := τ.diagram_sign hs hl
  rw [unmark_sig,Prod.mk.injEq] at he
  have hr := starLift_tail (s := .Dstar) (z := τ.signature) rfl τ.diagram_typed
    (Prod.ext (Int.ofNat_inj.mp he.1) (Int.ofNat_inj.mp he.2))
  rwa [show τ.diagram.tail = (descentD hs hl τ).diagram by
    rw [augment_DStar hs hl, ILS.augment,List.tail_cons]] at hr

/-- Evaluate (11.2) by integral operators, starting from the empty basis element. -/
noncomputable def linearC : {n : ℕ} → {a b : Fin n → ℕ} →
    Separated a b → CStar a b → MarkedCycle
  | 0, _, _, _, _ => generator []
  | _ + 1, _, _, hs, τ =>
    let σ := descentC hs τ
    starLift .Cstar τ.sign (starLift .Dstar σ.signature
      (linearC hs.rest (descentD hs.rest hs.left σ)))

noncomputable def linearD (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i)
    (τ : DStar m a b) : MarkedCycle :=
  starLift .Dstar τ.signature (linearC hs (descentD hs hl τ))

theorem linearC_eq (hs : Separated a b) (τ : CStar a b) :
    linearC hs τ = generator (foldC hs τ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [linearC]
    dsimp only
    rw [ih,foldC_eq,liftD_linear,liftD_diagram,liftC_linear,liftC_diagram,foldC_eq]

theorem linearD_eq (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i) (τ : DStar m a b) :
    linearD hs hl τ = generator (foldD hs hl τ) := by
  rw [linearD,linearC_eq,foldC_eq,liftD_linear,liftD_diagram,foldD_eq]

/-- The full inputs still include the original primitive selection. -/
noncomputable def markedC (h : OrbitInput dp .C) (t : ExtC dp) : MarkedCycle :=
  linearC (input_C h).separated (reduceC h t)

noncomputable def markedD (h : OrbitInput dp .D) (t : ExtD dp) : MarkedCycle :=
  linearD (input_D h).tail.separated (input_D h).left (reduceD h t)

theorem markedC_eq (h : OrbitInput dp .C) (t : ExtC dp) :
    markedC h t = putMarks (basis (rowsOfC h t)) := by
  rw [markedC,linearC_eq,putMarks_basis,rowsOfC,Function.comp_apply,evalC,foldC_eq,
    (reduceC h t).diagram_typed.star_positive rfl]

theorem markedD_eq (h : OrbitInput dp .D) (t : ExtD dp) :
    markedD h t = putMarks (basis (rowsOfD h t)) := by
  rw [markedD,linearD_eq,putMarks_basis,rowsOfD,Function.comp_apply,evalD,foldD_eq,
    (reduceD h t).diagram_typed.star_positive rfl]

theorem Corresponds.marked_bijOn {A : Type} {s : BMSZ.Analysis.Kind} {xs : DualPart}
    {f : A → SYD} {p : A → Signs} (hc : Corresponds s xs f p) (hq : quaternionic s)
    (z : Signs) :
    Set.BijOn (fun t ↦ putMarks (basis (f t))) {t | p t = z} (markedFibre s xs z) := by
  have hb := hc.prop_4_11 z
  refine ⟨fun _ ht ↦ putMarks_mem (hb.mapsTo ht),?_,?_⟩
  · intro x hx y hy he
    apply hb.injOn hx hy
    simpa only [forget_putMarks,Function.comp_apply] using congrArg forget he
  · intro c h
    obtain ⟨x,hx,he⟩ := hb.surjOn (forget_mem h)
    exact ⟨x,hx,(congrArg putMarks he).trans (putMarks_forget hq (markedFibre_span h))⟩

theorem fixed_markedC (h : OrbitInput dp .C) (z : Signs) :
    Set.BijOn (markedC h) {t | t.2.sign = z} (markedFibre .Cstar (bvCols dp .C) z) := by
  rw [funext (markedC_eq h)]
  exact (fixed_C h).marked_bijOn rfl z

theorem fixed_markedD (h : OrbitInput dp .D) (z : Signs) :
    Set.BijOn (markedD h) {t | t.2.signature = z} (markedFibre .Dstar (bvCols dp .D) z) := by
  rw [funext (markedD_eq h)]
  exact (fixed_D h).marked_bijOn rfl z

end Quaternionic
