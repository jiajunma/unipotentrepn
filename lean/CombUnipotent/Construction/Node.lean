import CombUnipotent.Construction.Parameters
import CombUnipotent.MYD.CMQuasi

/-! # Ordinary extended parameters in the recursion (3.16) -/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

/-- A painting with the actual label B⁺ or B⁻, before twisting by det. -/
@[ext] structure Node (xs : DualPart) where
  t : PBP
  w : PPSet
  valid : OrbitInput xs t.γ
  mem : (t,w) ∈ extended xs t.γ

namespace Node
variable {xs : DualPart} {a : ℕ} {γ δ : RootType}

def kind (p : Node xs) := ordinary p.t.γ
def sign (p : Node xs) := p.t.signature

def pre (p : Node xs) : Fin 2 := if oddFree p.kind then 0 else p.w.epsilon
def post (p : Node xs) : Fin 2 := if oddFree p.kind then p.t.epsilon else 0

/-- Equality of cycles here means equality in the free abelian group. -/
noncomputable def cycle (p : Node xs) (e : Fin 2) :=
  ACResult.realize ((p.t.cycle p.w).pre e)

def source (p : Node (a :: xs)) : Node xs :=
  let h := descent_input p.valid p.mem p.t.isDescent_descended
  ⟨p.t.descended,p.w.descend p.t.γ,h.1,h.2⟩

theorem source_kind (p : Node (a :: xs)) : p.source.kind = p.kind.dual := by
  change ordinary p.t.descended.γ = _
  rw [p.t.isDescent_descended.label]
  exact (descent_labels (dp := xs) p.t.isLiftFrom_nextType).1

theorem orth (ho : PBP.IsB γ ∨ γ = .D) : oddFree (ordinary γ) :=
  by rcases ho with (rfl|rfl)|rfl <;> rfl

theorem symp (hm : γ = .C ∨ γ = .M) : oddFree (ordinary γ) = false :=
  by rcases hm with rfl|rfl <;> rfl

theorem same_symp (hm : γ = .C ∨ γ = .M) (hk : ordinary γ = ordinary δ) : γ = δ := by
  rcases hm with rfl|rfl <;> cases δ <;> first | rfl | simp [ordinary] at hk

theorem eq_of_empty {p q : Node []} (hk : p.kind = q.kind) (hz : p.sign = q.sign) : p = q := by
  have he := empty_depth p.valid p.mem
  have hf := empty_depth q.valid q.mem
  have hl : p.t.γ = q.t.γ := by
    have hs := PBP.empty_signature he
    rw [show p.t.signature = q.t.signature from hz,PBP.empty_signature hf] at hs
    unfold kind at hk
    cases h₁ : p.t.γ <;> cases h₂ : q.t.γ <;>
      first | rfl | simp [ordinary,PBP.tag,h₁,h₂] at hs hk
  have hw (r : Node []) : r.w = ∅ := by
    have hw := (extended_iff.mp r.mem).2
    rwa [selections_empty,Finset.mem_singleton] at hw
  exact Node.ext (PBP.empty_eq he hf hl) ((hw _).trans (hw _).symm)

theorem sign_CM (p : Node xs) (hm : p.t.γ = .C ∨ p.t.γ = .M) :
    p.sign = (specialSize xs p.t.γ,specialSize xs p.t.γ) :=
  signature_CM hm p.valid.parity (Finset.mem_powerset.mpr (Finset.empty_subset _))
    ⟨p.t,(mem_atSelection _ _ _ _).mp (extended_iff.mp p.mem).1⟩

theorem orth_source {p q : Node (a :: xs)} (hk : p.kind = q.kind)
    (ho : PBP.IsB p.t.γ ∨ p.t.γ = .D) : p.source.sign = q.source.sign := by
  have hh : p.source.t.γ = .C ∨ p.source.t.γ = .M := by
    have ht := p.source_kind
    unfold kind at ht
    rcases ho with (ha|ha)|ha <;> rw [ha] at ht <;>
      cases he : p.source.t.γ <;> rw [he] at ht <;> first | contradiction | simp
  have hs := same_symp hh (show p.source.kind = q.source.kind by rw [source_kind,source_kind,hk])
  rw [p.source.sign_CM hh,q.source.sign_CM (hs ▸ hh),hs]

theorem bd (p : Node (a :: xs)) (ho : PBP.IsB p.t.γ ∨ p.t.γ = .D) :
    BDInput (a :: xs) p.t p.w :=
  BDInput.of_mem p.valid p.mem ho (by simp)

theorem type_cases (p : Node xs) : (PBP.IsB p.t.γ ∨ p.t.γ = .D) ∨ p.t.γ = .C ∨ p.t.γ = .M := by
  cases p.t.γ <;> decide

/-- With the source known, both bits in (3.16) and the target form
recover the original painting and the entire subset of primitive pairs. -/
theorem recover {p q : Node (a :: xs)} (hk : p.kind = q.kind) (hz : p.sign = q.sign)
    (hc : p.source = q.source) (hi : p.pre = q.pre) (ho : p.post = q.post) : p = q := by
  have ht : p.t.descended = q.t.descended := congrArg Node.t hc
  have hs : q.t.IsDescent p.t.descended := ht.symm ▸ q.t.isDescent_descended
  have hw : p.w.descend p.t.γ = q.w.descend q.t.γ := congrArg Node.w hc
  rcases p.type_cases with h|h
  · have hq := (q.type_cases.resolve_right fun hq ↦ by
      have h₁ := orth h
      have h₂ := symp hq
      rw [show ordinary p.t.γ = ordinary q.t.γ from hk,h₂] at h₁
      contradiction)
    simp only [post,kind,orth h,orth hq,↓reduceIte] at ho
    rw [PPSet.descend_orthogonal h,PPSet.descend_orthogonal hq] at hw
    exact Node.ext (prop_3_15_b (special_of_extended p.mem) (special_of_extended q.mem)
      h hk p.t.isDescent_descended hs hz ho) hw
  · have he := same_symp h (show ordinary p.t.γ = ordinary q.t.γ from hk)
    have hq := special_of_extended q.mem
    unfold Special at hq
    rw [← he] at hq
    have h₁ := cm_injective h (extended_iff.mp p.mem).1 hq p.t.isDescent_descended hs
    simp only [pre,kind,← he,symp h,Bool.false_eq_true,↓reduceIte] at hi
    rw [← he,PPSet.descend_symplectic h,PPSet.descend_symplectic h] at hw
    exact Node.ext h₁ (by rw [← PPSet.prepend_descend p.w,hw,hi,PPSet.prepend_descend])

end Node
end BMSZ.Construction
