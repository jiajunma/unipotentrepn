import CombUnipotent.Howe.CenterFunctional

/-!
# The two tails in the orthogonal--symplectic pair

The compact test with highest partition u has shifted coordinates
uᵢ + m/2 - i on both sides up to the smaller rank, where m is the
orthogonal dimension and indices start at one. On the excess coordinates
of the symplectic side reverse the order and change signs.
-/

noncomputable section
namespace BMSZ.Howe.CenterTransfer
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.RootDensity Theory Theory.GoodOscillator
open scoped Classical

def orthDim (s a : Signature) : ℕ :=
  match s.kind with
  | .B | .D | .Dstar => s.dim
  | .C | .M | .Cstar => a.dim

def start (s a : Signature) : ℂ := (orthDim s a : ℂ)/2 - 1

def padding (s a : Signature) : List ℂ :=
  sample (start s a - (a.dim/2 : ℕ)) (List.replicate (Neutral.jump s a) 0)

def top (s a : Signature) (u : List ℕ) : List ℂ := sample (start s a) u ++ padding s a

variable {s a : Signature}

theorem start_swap (h : a.kind = s.kind.dual) : start s a = start a s := by
  unfold start orthDim
  rw [h]
  cases s.kind <;> rfl

theorem point_length (s a : Signature) :
    (Center.point (Neutral.tail s a)).length = Neutral.jump s a := by
  simp [Center.point,Neutral.tail]

theorem padding_length (s a : Signature) : (padding s a).length = Neutral.jump s a := by
  rw [padding,sample_length,List.length_replicate]

theorem top_length (h : a.dim/2 ≤ s.dim/2) {u : List ℕ} (hu : u.length = a.dim/2) :
    (top s a u).length = s.dim/2 := by
  rw [top,List.length_append,padding_length,sample_length,hu,Neutral.jump]
  omega

theorem empty_padding (h : s.dim/2 ≤ a.dim/2) : padding s a = [] :=
  List.eq_nil_of_length_eq_zero ((padding_length s a).trans (Nat.sub_eq_zero_of_le h))

theorem sample_append (x : ℂ) (u v : List ℕ) :
    sample x (u ++ v) = sample x u ++ sample (x-u.length) v := by
  induction u generalizing x with
  | nil => simp [sample]
  | cons i u ih =>
    rw [List.cons_append,sample,sample,ih,List.cons_append,List.length_cons]
    rw [show x-1-u.length = x-↑(u.length+1) by push_cast;ring]

theorem padded (s a : Signature) {u : List ℕ} (hu : u.length = a.dim/2) :
    top s a u = sample (start s a) (u ++ List.replicate (Neutral.jump s a) 0) := by
  rw [sample_append,hu];rfl

theorem sample_zero (x : ℂ) (n i : ℕ)
    (hi : i < (sample x (List.replicate n 0)).length) :
    (sample x (List.replicate n 0))[i] = x - i := by
  induction n generalizing x i with
  | zero => simp [sample] at hi
  | succ n ih =>
    simp only [List.replicate_succ,sample] at hi ⊢
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getElem_cons_succ,ih]
      push_cast
      ring

theorem padding_eq (i : ℕ) (h : i < (padding s a).length) :
    (padding s a)[i] = start s a - (a.dim/2 : ℕ) - i := sample_zero _ _ _ h

theorem point_eq (i : ℕ) (h : i < (Center.point (Neutral.tail s a)).length) :
    (Center.point (Neutral.tail s a))[i] = (Neutral.entry s.kind s.dim a.dim i : ℂ) / 2 := by
  simp [Center.point,Neutral.tail]

theorem orthogonal_padding
    (ho : s.kind = .B ∨ s.kind = .D ∨ s.kind = .Dstar) :
    padding s a = Center.point (Neutral.tail s a) := by
  apply List.ext_getElem
  · rw [padding_length,point_length]
  intro i hi hj
  rw [padding_eq i hi,point_eq i hj]
  rcases ho with e|e|e <;> simp only [start,orthDim,Neutral.entry,e,
    Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_one,Int.cast_natCast] <;> ring

theorem symplectic_padding
    (hs : s.kind = .M ∨ s.kind = .C ∨ s.kind = .Cstar) :
    padding s a = (Center.point (Neutral.tail s a)).reverse.map Neg.neg := by
  have he : s.dim % 2 = 0 := by
    have h := s.valid
    rcases hs with e|e|e <;> rw [e] at h <;> simp only [Valid] at h <;>
      unfold Signature.dim <;> omega
  apply List.ext_getElem
  · rw [padding_length,List.length_map,List.length_reverse,point_length]
  intro i hi hj
  rw [padding_eq i hi,List.getElem_map,List.getElem_reverse,point_eq]
  simp only [point_length]
  rw [padding_length,Neutral.jump] at hi
  have he' : (s.dim : ℂ) = 2 * (↑(s.dim/2) : ℂ) := by exact_mod_cast (show s.dim = 2*(s.dim/2) by omega)
  have hh : (↑(Neutral.jump s a - 1 - i) : ℂ) =
      (↑(s.dim/2) : ℂ) - ↑(a.dim/2) - 1 - i := by
    unfold Neutral.jump
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  rcases hs with e|e|e <;> simp only [start,orthDim,Neutral.entry,e] <;>
    push_cast <;> rw [hh,he'] <;> ring

end BMSZ.Howe.CenterTransfer
