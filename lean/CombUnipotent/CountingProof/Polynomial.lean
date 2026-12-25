import CombUnipotent.CountingProof.SelectedCM
import CombUnipotent.Orbit.Dimension

/-!
# Dense coefficients for the signature recurrences

The sum of the two exponents is prescribed by the ambient dimension.
It is therefore enough to store one natural number per positive index.
Products below iterate over the short list for a *single* tail only.
-/

namespace SignatureCounts.Dense

abbrev Poly := List ℕ

def plus : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x+y) :: plus a b

def pad (d : ℕ) (a : Poly) : Poly := List.replicate d 0 ++ a

def Represents (a : Poly) (l : Terms) : Prop :=
  ∀ i, a.getD i 0 = (l.map Prod.fst).count i

variable {a b : Poly} {l r : Terms}

theorem plus_entry (a b : Poly) (i : ℕ) :
    (plus a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction a generalizing b i with
  | nil => simp [plus]
  | cons x a ih =>
    cases b with
    | nil => simp [plus]
    | cons y b => simp only [List.getD_eq_getElem?_getD] at ih; cases i <;> simp [plus,ih]

theorem pad_entry (d i : ℕ) (a : Poly) :
    (pad d a).getD i 0 = if d ≤ i then a.getD (i-d) 0 else 0 := by
  induction d generalizing i with
  | zero => simp [pad]
  | succ d ih =>
    rw [show pad (d+1) a = 0 :: pad d a by simp [pad,List.replicate_succ]]
    simp only [List.getD_eq_getElem?_getD] at ih; cases i <;> simp [ih]

theorem zero : Represents [] [] := by intro i; simp

theorem one : Represents [1] [(0,0)] := by
  intro i
  cases i <;> simp

theorem Represents.add (ha : Represents a l) (hb : Represents b r) :
    Represents (plus a b) (l ++ r) := by
  intro i
  rw [plus_entry,ha,hb,List.map_append,List.count_append]

theorem Represents.translate (ha : Represents a l) (u : Exponent) :
    Represents (pad u.1 a) (shift u l) := by
  intro i
  rw [pad_entry]
  split
  · next hi =>
    rw [ha,List.count_eq_countP,List.countP_map,List.count_eq_countP,shift,
      List.countP_map,List.countP_map]
    apply List.countP_congr
    intro x _
    simp only [Function.comp_apply,beq_iff_eq]
    omega
  · next hi =>
    symm
    apply List.count_eq_zero.mpr
    simp only [shift,List.mem_map,Prod.exists]
    rintro ⟨x,y,⟨p,q,_,he⟩,rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    omega

theorem Represents.perm (ha : Represents a l) (hp : l.Perm r) : Represents a r :=
  fun i ↦ (ha i).trans ((hp.map Prod.fst).count_eq i)

/-- The common total degree allows exact recovery of the two-variable coefficient. -/
theorem Represents.at_signature (ha : Represents a l) {n : ℕ}
    (hd : ∀ u ∈ l, u.1 + u.2 = n) (z : Exponent) :
    coeff l z = if z.1 + z.2 = n then a.getD z.1 0 else 0 := by
  split
  · next he =>
    rw [ha,coeff,List.count_eq_countP,List.count_eq_countP,List.countP_map]
    apply List.countP_congr
    intro x hx
    simp only [Function.comp_apply,beq_iff_eq,Prod.ext_iff]
    have := hd x hx
    omega
  · next he => exact List.count_eq_zero.mpr fun hz ↦ he (hd _ hz)

def times (z : ℕ) (l : Terms) (b : Poly) : Poly :=
  l.foldr (fun x t ↦ plus (pad (z + x.1) b) t) []

theorem Represents.mul (hb : Represents b r) (z : ℕ) (l : Terms) :
    Represents (times z l b) (product z l r) := by
  induction l with
  | nil => exact zero
  | cons x l ih => exact (hb.translate (z+x.1,z+x.2)).add ih

def ofTerms (l : Terms) : Poly := times 0 l [1]

theorem ofTerms_spec (l : Terms) : Represents (ofTerms l) l := by
  have he : product 0 l [(0,0)] = l := by simp [product,shift]
  exact (one.mul 0 l).perm (List.Perm.of_eq he)

structure Vector where
  d : Poly
  cr : Poly
  s : Poly
  deriving Repr

def Vector.get (a : Vector) : TailClass → Poly
  | .DD => a.d
  | .RC => a.cr
  | .SS => a.s

def Vector.all (a : Vector) : Poly := plus (plus a.d a.cr) a.s

def Correct (a : Vector) (t : Triple) := ∀ c, Represents (a.get c) (t.get c)

def ofTriple (t : Triple) : Vector := ⟨ofTerms t.d,ofTerms t.cr,ofTerms t.s⟩

theorem ofTriple_spec (t : Triple) : Correct (ofTriple t) t :=
  fun c ↦ by cases c <;> exact ofTerms_spec _

theorem Correct.all {v : Vector} {t : Triple} (h : Correct v t) :
    Represents v.all t.all := ((h .DD).add (h .RC)).add (h .SS)

def advance (k z : ℕ) (strict : Bool) (a : Vector) : Vector :=
  let part := fun c ↦
    if strict then times z ((tailD k).get c) a.all
    else plus (times z ((tailD k).get c) a.d) (times z ((blocked k).get c) a.cr)
  ⟨part .DD,part .RC,part .SS⟩

theorem advance_spec {v : Vector} {t : Triple} (h : Correct v t) (k z : ℕ) (strict : Bool) :
    Correct (advance k z strict v) (step k z strict t) := by
  intro c
  rw [step_get]
  cases strict
  · cases c <;> exact ((h .DD).mul _ _).add ((h .RC).mul _ _)
  · cases c <;> exact h.all.mul _ _

def compute (b : Bool) : DualPart → Vector
  | [] => ofTriple (recurse b [])
  | [x] => ofTriple (recurse b [x])
  | x :: y :: l =>
    advance ((x-y)/2+1) (y-1) (decide (y > l.head?.getD 0)) (compute b l)

theorem compute_spec (b : Bool) (xs : DualPart) :
    Correct (compute b xs) (recurse b xs) := by
  match xs with
  | [] => exact ofTriple_spec _
  | [_] => exact ofTriple_spec _
  | x :: y :: l => exact advance_spec (compute_spec b l) _ _ _

end SignatureCounts.Dense
