import CombUnipotent.CountingProof.QuaternionicRows

/-!
# The signed cycles of §11.6 and the fibres of a fixed quaternionic real form

The codomain consists of all typed diagrams of the BV shape. It is
defined independently of the parametrization by painting boundaries.
-/

noncomputable section

namespace Quaternionic

open BMSZ.Analysis (Kind)
open BMSZ.Orbit (SYD Signs)
open BMSZ.Orbit.SYD

variable {s : Kind} {xs : DualPart} {A B : Type} {f : A → SYD} {p : A → Signs}
  {E F : SYD} {n : ℕ} {a b : Fin n → ℕ} {m : ℕ}

def Diagrams (s : Kind) (xs : DualPart) : Set Cycle :=
  {L | ∃ E, Typed s E ∧ HasShape E xs ∧ basis E = L}

def Fibre (s : Kind) (xs : DualPart) (t : Signs) : Set Cycle :=
  {L | ∃ E, Typed s E ∧ HasShape E xs ∧ sig E = t ∧ basis E = L}

theorem basis_iff : basis E = basis F ↔ point E = point F := by
  classical
  constructor
  · intro h
    by_contra hn
    have he := DFunLike.congr_fun h (point E)
    simp [basis,hn] at he
  · intro h; rw [basis,basis,h]

structure Corresponds (s : Kind) (xs : DualPart) (f : A → SYD) (p : A → Signs) : Prop where
  valid : ∀ t, Typed s (f t) ∧ HasShape (f t) xs
  signature : ∀ t, sig (f t) = p t
  inj : Function.Injective fun t ↦ point (f t)
  onto : ∀ E, Typed s E → HasShape E xs → ∃ t, point (f t) = point E

namespace Corresponds

variable (h : Corresponds s xs f p)
include h

theorem transport (e : B ≃ A) : Corresponds s xs (f ∘ e) (p ∘ e) := by
  refine ⟨fun t ↦ h.valid _,fun t ↦ h.signature _,h.inj.comp e.injective,?_⟩
  intro E ht he
  obtain ⟨t,h'⟩ := h.onto E ht he
  exact ⟨e.symm t,by rw [Function.comp_apply,e.apply_symm_apply,h']⟩

/-- Proposition 4.10. The single term has coefficient one and the prescribed signature. -/
theorem prop_4_10 (t : A) :
    (basis (f t)).support = {point (f t)} ∧ basis (f t) (point (f t)) = 1 ∧
      basis (f t) ∈ Fibre s xs (p t) := by
  exact ⟨Finsupp.support_single _ one_ne_zero,Finsupp.single_eq_same,
    f t,(h.valid t).1,(h.valid t).2,h.signature t,rfl⟩

theorem prop_11_18 :
    Function.Injective (basis ∘ f) ∧ Set.range (basis ∘ f) = Diagrams s xs := by
  refine ⟨fun _ _ he ↦ h.inj (basis_iff.mp he),?_⟩
  ext L
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨f t,(h.valid t).1,(h.valid t).2,rfl⟩
  · rintro ⟨E,ht,he,rfl⟩
    obtain ⟨t,h'⟩ := h.onto E ht he
    exact ⟨t,basis_iff.mpr h'⟩

theorem prop_4_11 (z : Signs) :
    Set.BijOn (basis ∘ f) {t | p t = z} (Fibre s xs z) := by
  refine ⟨fun t ht ↦ ?_,h.prop_11_18.1.injOn,?_⟩
  · exact ⟨f t,(h.valid t).1,(h.valid t).2,(h.signature t).trans ht,rfl⟩
  · rintro _ ⟨E,ht,he,hz,rfl⟩
    obtain ⟨t,h'⟩ := h.onto E ht he
    exact ⟨t,(h.signature t).symm.trans ((fc_sig_congr h').2.trans hz),basis_iff.mpr h'⟩

/-- The counting identity before identifying signed diagrams with geometric orbits. -/
theorem prop_10_15 (z : Signs) : Nat.card {t // p t = z} = Nat.card (Fibre s xs z) :=
  Nat.card_congr (Equiv.ofBijective _ (h.prop_4_11 z).bijective)

theorem nonempty : Nonempty A ↔ (Diagrams s xs).Nonempty := by
  rw [← h.prop_11_18.2]
  exact ⟨fun ⟨t⟩ ↦ ⟨_,t,rfl⟩,fun ⟨_,t,_⟩ ↦ ⟨t⟩⟩

end Corresponds

def CStar.sign (τ : CStar a b) : Signs := (τ.p,τ.q)

def evalC (hs : Separated a b) (τ : CStar a b) := ILS.unmark (foldC hs τ)
def evalD (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i) (τ : DStar m a b) :=
  ILS.unmark (foldD hs hl τ)

theorem evalC_eq (hs : Separated a b) (τ : CStar a b) :
    evalC hs τ = signedC a b (cycleC hs τ) := by
  rw [evalC,foldC_eq]; rfl

theorem evalD_eq (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i) (τ : DStar m a b) :
    evalD hs hl τ = signedD m a b (cycleD hs hl τ) := by
  rw [evalD,foldD_eq]; rfl

theorem correspondence_C (hs : Separated a b) (hc : Columns a b xs) :
    Corresponds .Cstar xs (evalC hs) CStar.sign := by
  constructor
  · intro t
    rw [evalC_eq]
    exact ⟨(signedC_spec hs hc _).1,(signedC_spec hs hc _).2.1⟩
  · intro t
    rw [evalC,foldC_eq]
    have h := t.diagram_sign hs
    rw [unmark_sig,Prod.mk.injEq] at h
    exact Prod.ext (by dsimp [CStar.sign]; omega) (by dsimp [CStar.sign]; omega)
  · intro t u he
    simp only [evalC_eq] at he
    exact (cycleC hs).injective (signedC_injective a b he)
  · intro E ht he
    obtain ⟨r,hr⟩ := signedC_surj hs hc ht he
    exact ⟨(cycleC hs).symm r,by rw [evalC_eq,Equiv.apply_symm_apply,hr]⟩

theorem correspondence_D (hs : Separated a b) (hc : Columns a b xs.tail)
    (hh : BMSZ.Orbit.first xs = 2*m) (hl : ∀ i, b i ≤ leftD m a i) :
    Corresponds .Dstar xs (evalD hs hl) DStar.signature := by
  constructor
  · intro t
    rw [evalD_eq]
    exact signedD_spec hs hc hh hl _
  · intro t
    rw [evalD,foldD_eq]
    have h := t.diagram_sign hs hl
    rw [unmark_sig,Prod.mk.injEq] at h
    exact Prod.ext (Int.ofNat_inj.mp h.1) (Int.ofNat_inj.mp h.2)
  · intro t u he
    simp only [evalD_eq] at he
    exact (cycleD hs hl).injective (signedD_injective m a b he)
  · intro E ht he
    obtain ⟨r,hr⟩ := signedD_surj hs hc hh ht he
    exact ⟨(cycleD hs hl).symm r,by rw [evalD_eq,Equiv.apply_symm_apply,hr]⟩

end Quaternionic
