import CombUnipotent.Annihilator.WordSpan

/-! # Extending a symbol calculation from ordered basis words -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Word
open Module
open scoped Classical

variable {I J G A C : Type} [AddCommGroup G] [Module ℂ G]
  [Ring A] [Algebra ℂ A] [CommRing C] [Algebra ℂ C]
  (F : Dual ℂ A) (T : Dual ℂ C) (d : ℕ)

theorem extend_word (b : Basis I ℂ G) (f : G →ₗ[ℂ] A) (g : G →ₗ[ℂ] C)
    (h : ∀ l : List I, l.length ≤ d →
      F (word (f ∘ b) l) = T (word (g ∘ b) l))
    (l : List G) (hl : l.length ≤ d) : F (word f l) = T (word g l) := by
  suffices hall : ∀ s : List I, s.length + l.length ≤ d →
      F (word (f ∘ b) s * word f l) = T (word (g ∘ b) s * word g l) by
    simpa [word] using hall [] (by simpa)
  clear hl
  induction l with
  | nil =>
    intro s hs
    simpa [word] using h s (by simpa using hs)
  | cons x l ih =>
    intro s hs
    rw [List.length_cons] at hs
    rw [word_cons,word_cons,← mul_assoc,← mul_assoc]
    have hx := b.mem_span x
    induction hx using Submodule.span_induction with
    | mem _ hi =>
      obtain ⟨i,rfl⟩ := hi
      simpa [word] using ih (s++[i]) (by rw [List.length_append,List.length_singleton]; omega)
    | zero => simp
    | add _ _ _ _ h k => rw [map_add,map_add,mul_add,mul_add,add_mul,add_mul,map_add,map_add,h,k]
    | smul c _ _ h => rw [map_smul,map_smul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,
        smul_mul_assoc,map_smul,map_smul,h]

/-- If the commutator lowers degree and the right hand side kills
all shorter words, it is enough to evaluate one ordering per multiset. -/
theorem ordered_symbol (f : I → A) (g : I → C)
    (hc : ∀ i j, f i * f j - f j * f i ∈ interval f 0 2)
    (hz : ∀ l : List I, l.length < d → T (word g l) = 0)
    (w : J → List I) (hw : Function.Surjective fun j ↦ (w j : Multiset I))
    (h : ∀ j, (w j).length ≤ d → F (word f (w j)) = T (word g (w j)))
    (l : List I) (hl : l.length ≤ d) : F (word f l) = T (word g l) := by
  induction l using WellFounded.induction (measure (List.length (α := I))).wf with
  | _ l ih =>
    obtain ⟨j,hj⟩ := hw (l : Multiset I)
    have hp : l.Perm (w j) := Multiset.coe_eq_coe.mp hj.symm
    have hu : interval f 0 l.length ≤ F.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s,⟨_,hs⟩,rfl⟩
      have hd := lt_of_lt_of_le hs hl
      exact (ih s hs hd.le).trans (hz s hd)
    have he := LinearMap.mem_ker.mp (hu (swap_error f hc hp))
    rw [map_sub,sub_eq_zero] at he
    rw [he,h j (hp.length_eq ▸ hl)]
    exact congrArg T (hp.map g).prod_eq.symm

end BMSZ.Counting.Continuation.AV.Word
