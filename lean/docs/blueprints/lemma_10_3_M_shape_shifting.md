# Lemma 10.3: Complete Proof of Type M Shape Shifting

Reference: [BMSZb] Section 10.2, Lemma 10.3.

## Lean Formalization
- Main theorems: `lemma_10_3_M`, `prop_10_2_PBP_M` in `CountingProof/Section10.lean`
- Shape-shift construction: `shapeShiftM`, `shapeShiftM_involution`, `card_PBPSet_M_shapeShift` in `CountingProof/ShapeShift.lean`

---

## 0. Notation

- Type M PBP τ = (P, Q, M), where P has symbols {•, s, c} and Q has symbols {•, r, d}.
- layerOrd: •=0, s=1, r=2, c=3, d=4.
- translateM: •↔•, s↔r, c↔d. That is, translateM establishes a correspondence between {•,s,c} and {•,r,d}.
- c_k(X) := X.colLen(k-1) (1-based column numbering). Here we use 0-based indexing, P.colLen(j).
- PBP axioms: sym_P, sym_Q, dot_match, mono_P, mono_Q, row_s, row_r, col_c_P, col_c_Q, col_d_P, col_d_Q.
- layerMonotone(D) := ∀ i₁ j₁ i₂ j₂, i₁≤i₂ → j₁≤j₂ → (i₂,j₂) ∈ D.shape → D.paint(i₁,j₁).lo ≤ D.paint(i₂,j₂).lo.
  Note that (i₁,j₁) need not lie in shape. If it lies outside, then paint = •(lo=0), and the condition holds automatically.

---

## 1. Preconditions

Let τ be a type M PBP with P.shape = μP and Q.shape = μQ.

Let p = P.colLen(0), q = Q.colLen(0). The conditions for both shapes to remain Young diagrams after swapping the first columns are

- q ≥ P.colLen(1).
- p ≥ Q.colLen(1).

The first condition ensures that the first column of the new left diagram is at least as long as the second, and the second condition ensures the same for the new right diagram. The remaining columns retain their original monotonicity on each side.
For shape shifting over an arbitrary choice set, see [Pairwise Shape Shifting](../../blueprint/src/chapters/pair_shift.tex).

---

## 2. Definition of T(τ)

**Target shapes**:
- μP' := "col 0 has length q = μQ.colLen(0), and the remaining columns agree with μP"
- μQ' := "col 0 has length p = μP.colLen(0), and the remaining columns agree with μQ"

Membership relations:
- (i, 0) ∈ μP' ↔ i < q ↔ (i, 0) ∈ μQ
- (i, j+1) ∈ μP' ↔ (i, j+1) ∈ μP
- (i, 0) ∈ μQ' ↔ i < p ↔ (i, 0) ∈ μP
- (i, j+1) ∈ μQ' ↔ (i, j+1) ∈ μQ

For μP' to be a valid YD, we need q ≥ μP.colLen(1). The preconditions guarantee this. ✓
For μQ' to be a valid YD, we need p ≥ μQ.colLen(1). The preconditions guarantee this. ✓

**Definition of Paint**:

```
T(τ).P.paint(i, 0) = translateM(τ.Q.paint(i, 0))
T(τ).P.paint(i, j+1) = τ.P.paint(i, j+1)

T(τ).Q.paint(i, 0) = translateM(τ.P.paint(i, 0))
T(τ).Q.paint(i, j+1) = τ.Q.paint(i, j+1)
```

**paint_outside**: If (i,j) ∉ shape, then paint = •.
- (i,0) ∉ μP' → (i,0) ∉ μQ → τ.Q.paint(i,0) = • → translateM(•) = •.✓
- (i,j+1) ∉ μP' → (i,j+1) ∉ μP → τ.P.paint(i,j+1) = •.✓
- Similarly for Q'. ✓

---

## 3. Verification of the PBP Axioms

### 3.1 sym_P: T(τ).P.paint(i,j) ∈ {•, s, c} (allowed set on the left in type M)

- **j = 0**: translateM(Q(i,0)). If (i,0) ∈ μQ, then Q(i,0) ∈ {•,r,d} → translateM yields a value in {•,s,c}. ✓
  If (i,0) ∉ μQ, then Q(i,0) = • → translateM = •. ✓
- **j ≥ 1**: P(i,j) ∈ {•,s,c} (original sym_P). ✓

### 3.2 sym_Q: T(τ).Q.paint(i,j) ∈ {•, r, d} (allowed set on the right in type M)

- Symmetric argument. ✓

### 3.3 dot_match: T(τ).P(i,j) = • ∧ (i,j) ∈ μP' ↔ T(τ).Q(i,j) = • ∧ (i,j) ∈ μQ'

- **j = 0**:
  LHS = translateM(Q(i,0)) = • ∧ i < q
      = Q(i,0) = • ∧ (i,0) ∈ μQ   (translateM preserves •)

  RHS = translateM(P(i,0)) = • ∧ i < p
      = P(i,0) = • ∧ (i,0) ∈ μP

  The original dot_match gives P(i,0) = • ∧ (i,0) ∈ μP ↔ Q(i,0) = • ∧ (i,0) ∈ μQ.
  Hence LHS ↔ RHS. ✓

- **j ≥ 1**:
  LHS = P(i,j) = • ∧ (i,j) ∈ μP
  RHS = Q(i,j) = • ∧ (i,j) ∈ μQ
  Identical to the original dot_match. ✓

### 3.4 mono_P: layerMonotone(T(τ).P)

We must prove ∀ i₁ j₁ i₂ j₂, i₁≤i₂ → j₁≤j₂ → (i₂,j₂) ∈ μP' → T(τ).P(i₁,j₁).lo ≤ T(τ).P(i₂,j₂).lo.

**Case 1: j₁ ≥ 1, j₂ ≥ 1**
T(τ).P(i,j) = P(i,j). This follows from the original mono_P and (i₂,j₂) ∈ μP' ↔ (i₂,j₂) ∈ μP (j₂ ≥ 1). ✓

**Case 2: j₁ = 0, j₂ = 0** (both points in col 0)
T(τ).P(i₁,0) = translateM(Q(i₁,0)), T(τ).P(i₂,0) = translateM(Q(i₂,0)).
(i₂,0) ∈ μP' → (i₂,0) ∈ μQ → (i₂,0) ∈ τ.Q.shape.

- If (i₁,0) ∈ μQ, then Q(i₁,0), Q(i₂,0) ∈ {•,r,d}.
  The original mono_Q gives Q(i₁,0).lo ≤ Q(i₂,0).lo.
  translateM preserves order on {•,r,d} (•(0)→•(0), r(2)→s(1), d(4)→c(3), with relative order unchanged).
  Hence translateM(Q(i₁,0)).lo ≤ translateM(Q(i₂,0)).lo. ✓

- If (i₁,0) ∉ μQ, then (i₁,0) ∉ τ.Q.shape → Q(i₁,0) = • → translateM = •(lo=0) ≤ any value. ✓

**Case 3: j₁ ≥ 1, j₂ = 0**
j₁ ≥ 1 > 0 = j₂ contradicts j₁ ≤ j₂. Impossible.

**Case 4: j₁ = 0, j₂ ≥ 1** (col 0 → col ≥ 1, **key case**)

T(τ).P(i₁,0) = translateM(Q(i₁,0)).
T(τ).P(i₂,j₂) = P(i₂,j₂) (j₂ ≥ 1).
(i₂,j₂) ∈ μP' → (i₂,j₂) ∈ μP → (i₂,j₂) ∈ τ.P.shape.

**Sub-case 4a**: (i₁,0) ∉ μP' (i.e., (i₁,0) ∉ μQ)
T(τ).P(i₁,0) = • (paint_outside), lo = 0 ≤ any value. ✓

**Sub-case 4b**: (i₁,0) ∈ μP' (i.e., (i₁,0) ∈ μQ, i₁ < q) and (i₁,0) ∈ μP (i₁ < p)

Both shapes contain (i₁,0). We can now use dot_match from the original PBP.

Q(i₁,0) ∈ {•,r,d}. There are three cases.

- **Q(i₁,0) = •**: translateM = •(lo=0) ≤ any value. ✓

- **Q(i₁,0) = r**: translateM = s(lo=1). We must prove P(i₂,j₂).lo ≥ 1.

  For dot_match (original), we have Q(i₁,0) ≠ • and (i₁,0) ∈ μQ. Also, (i₁,0) ∈ μP.
  Hence P(i₁,0) ≠ • (otherwise the LHS of dot_match would hold and the RHS would fail).
  P(i₁,0) ∈ {s,c}, lo ≥ 1.
  The original mono_P gives P(i₁,0).lo ≤ P(i₂,j₂).lo (since i₁≤i₂, 0≤j₂, (i₂,j₂) ∈ μP).
  Hence P(i₂,j₂).lo ≥ 1 = translateM(r).lo. ✓

- **Q(i₁,0) = d**: translateM = c(lo=3). We must prove P(i₂,j₂).lo ≥ 3.

  As above, P(i₁,0) ≠ •, P(i₁,0) ∈ {s,c}.

  - If **P(i₁,0) = c** (lo=3), the original mono_P directly gives P(i₂,j₂).lo ≥ 3. ✓

  - If **P(i₁,0) = s** (lo=1):
    First prove (i₁,1) ∈ μP. By the lower set property, since (i₁,1) ≤ (i₂,j₂) (i₁≤i₂, 1≤j₂), (i₂,j₂) ∈ μP → (i₁,1) ∈ μP.

    The value of P(i₁,1):
    - P(i₁,1).lo ≥ P(i₁,0).lo = 1 (mono_P)
    - P(i₁,1) ≠ s (by **row_s**, P(i₁,0) = s and each row contains at most 1 s)
    - P(i₁,1) ∈ {•,s,c} \ {s} and lo ≥ 1.
      • has lo=0 < 1 and is excluded. s has already been excluded. This leaves c(lo=3).
    - Hence P(i₁,1) = c, lo = 3.

    The original mono_P gives P(i₁,1).lo ≤ P(i₂,j₂).lo. Hence P(i₂,j₂).lo ≥ 3. ✓

**Sub-case 4c**: (i₁,0) ∈ μP' but (i₁,0) ∉ μP (i.e., i₁ < q but i₁ ≥ p, possible only when p < q)

Here (i₁,0) ∉ μP, so P(i₁,0) = • (paint_outside).
We must determine whether (i₂,j₂) ∈ μP is possible (j₂ ≥ 1).

i₂ ≥ i₁ ≥ p = P.colLen(0) ≥ P.colLen(j₂) (YD column lengths are nonincreasing).
Hence i₂ ≥ P.colLen(j₂), i.e., (i₂,j₂) ∉ μP.
But (i₂,j₂) ∈ μP' (hypothesis), and j₂ ≥ 1 → (i₂,j₂) ∈ μP' ↔ (i₂,j₂) ∈ μP. Contradiction.

**Hence sub-case 4c is impossible** (hmem₂ fails). ✓

### 3.5 mono_Q: layerMonotone(T(τ).Q)

The argument is completely symmetric to mono_P, with the roles of P↔Q interchanged:
- translateM_mono_L replaces translateM_mono_R
- row_r replaces row_s
- The remaining structure is identical

Specifically, in Case 4b, P(i₁,0) = c → translateM = d(lo=4), and we need Q(i₂,j₂).lo ≥ 4:
- Q(i₁,0) ∈ {r,d} (dot_match)
- If Q(i₁,0) = d(lo=4), mono_Q gives the result directly. ✓
- If Q(i₁,0) = r(lo=2), then (i₁,1) ∈ μQ (lower set). Q(i₁,1) ≠ r (**row_r**), Q(i₁,1).lo ≥ 2, Q(i₁,1) ∈ {•,r,d} \ {r} and lo ≥ 2. • is excluded (lo=0), and r is excluded. This leaves d(lo=4). mono_Q gives the result. ✓

Sub-case 4c is likewise impossible. ✓

### 3.6 row_s: At most 1 s per row (across T(τ).P and T(τ).Q)

The allowed set for Q in type M is {•,r,d}, which **does not contain s**. T(τ).Q = translateM(P) or Q, with the following range:
- T(τ).Q(i,0) = translateM(P(i,0)), where P ∈ {•,s,c} → translateM yields a value in {•,r,d}. **No s**.
- T(τ).Q(i,j+1) = Q(i,j+1) ∈ {•,r,d}. **No s**.

Hence s occurs only in T(τ).P. We must prove that each row of T(τ).P contains at most 1 s.

Suppose T(τ).P(i,j₁) = s and T(τ).P(i,j₂) = s, with j₁ < j₂.

**Case j₁ = 0, j₂ ≥ 1**:
- T(τ).P(i,0) = translateM(Q(i,0)) = s → Q(i,0) = r.
- T(τ).P(i,j₂) = P(i,j₂) = s.

  By dot_match (original), Q(i,0) = r ≠ • → P(i,0) ≠ • (if (i,0) ∈ μP).
  P(i,0) ∈ {s,c}.

  - If P(i,0) = s, the original row_s → P(i,j₂) ≠ s (j₂ ≥ 1 ≠ 0). Contradiction. ✓
  - If P(i,0) = c(lo=3), mono_P → P(i,j₂).lo ≥ 3. But s.lo = 1 < 3. Contradiction. ✓
  - If (i,0) ∉ μP (i.e., p ≤ i < q, sub-case 4c), then P(i,j₂) = • (by the same argument as in 4c, i ≥ p ≥ P.colLen(j₂)). s ≠ •. Contradiction. ✓

**Case j₁ ≥ 1, j₂ ≥ 1**:
T(τ).P(i,j₁) = P(i,j₁) = s, T(τ).P(i,j₂) = P(i,j₂) = s.
The original row_s → j₁ = j₂ and side₁ = side₂. ✓

### 3.7 row_r: At most 1 r per row (across T(τ).P and T(τ).Q)

Symmetrically to row_s, r occurs only in T(τ).Q (the range of T(τ).P is {•,s,c}, which contains no r).
The argument uses row_r + mono_Q and is completely symmetric. ✓

### 3.8 col_c_P: At most 1 c per column of T(τ).P

- **col 0**: T(τ).P(i,0) = translateM(Q(i,0)) = c ↔ Q(i,0) = d.
  By the original col_d_Q, at most 1 d per column of Q → at most 1 d in col 0 → at most 1 c after translateM. ✓

- **col j ≥ 1**: T(τ).P(i,j) = P(i,j). Use the original col_c_P. ✓

### 3.9 col_c_Q: At most 1 c per column of T(τ).Q

The range of T(τ).Q is {•,r,d} (allowed set on the right in type M). **It contains no c**. Hence col_c_Q holds vacuously. ✓

(Specifically, in col 0, translateM({•,s,c}) = {•,r,d}, with no c. In col ≥ 1, the original Q ∈ {•,r,d}, with no c.)

### 3.10 col_d_P: At most 1 d per column of T(τ).P

The range of T(τ).P is {•,s,c} (allowed set on the left in type M). **It contains no d**. Vacuously true. ✓

### 3.11 col_d_Q: At most 1 d per column of T(τ).Q

- **col 0**: T(τ).Q(i,0) = translateM(P(i,0)) = d ↔ P(i,0) = c.
  The original col_c_P → at most 1 c in col 0 → at most 1 d after translateM. ✓

- **col j ≥ 1**: T(τ).Q(i,j) = Q(i,j). Use the original col_d_Q. ✓

---

## 4. Involution (T ∘ T = id)

Let τ' = T(τ). Then T(τ') satisfies the following:
- T(τ').P.paint(i,0) = translateM(τ'.Q.paint(i,0)) = translateM(translateM(τ.P.paint(i,0))) = τ.P.paint(i,0)
- T(τ').P.paint(i,j+1) = τ'.P.paint(i,j+1) = τ.P.paint(i,j+1)
- T(τ').Q.paint(i,0) = translateM(τ'.P.paint(i,0)) = translateM(translateM(τ.Q.paint(i,0))) = τ.Q.paint(i,0)
- T(τ').Q.paint(i,j+1) = τ'.Q.paint(i,j+1) = τ.Q.paint(i,j+1)

Shapes: For P'.shape in T(τ'), the length of col 0 = τ'.Q.colLen(0) = μP.colLen(0) = p, and cols ≥ 1 = τ'.P = μP.
Hence T(τ').P.shape = μP = τ.P.shape. Similarly, T(τ').Q.shape = μQ.

γ remains unchanged (both are M).

Hence T(T(τ)) = τ (both paint and shape are restored). ✓

---

## 5. Prop 10.2: Equality of Cardinalities

T: PBPSet .M μP μQ → PBPSet .M μP' μQ' is a well-defined map (Section 3 proves the PBP axioms).

The inverse of T is T itself (applied to (μP', μQ') → (μP, μQ)), since T ∘ T = id (Section 4).

Hence T is a bijection. It follows that

$$\text{card}(\text{PBPSet}\;.\text{M}\;\mu_P\;\mu_Q) = \text{card}(\text{PBPSet}\;.\text{M}\;\mu_{P'}\;\mu_{Q'})$$

where μP'.colLen(0) = μQ.colLen(0), μQ'.colLen(0) = μP.colLen(0), and the remaining columns are unchanged. ✓

---

## Verification Summary

| Axiom | Key argument | Original axioms used |
|-------|---------|---------------|
| sym_P | translateM: {•,r,d} → {•,s,c} | sym_Q |
| sym_Q | translateM: {•,s,c} → {•,r,d} | sym_P |
| dot_match | translateM preserves •. Use the original dot_match | dot_match |
| mono_P | Case 4b: dot_match + mono_P + **row_s** | mono_P, mono_Q, row_s, dot_match |
| mono_Q | Case 4b: dot_match + mono_Q + **row_r** | mono_Q, mono_P, row_r, dot_match |
| row_s | s occurs only in P'. mono_P + row_s rule out conflicts | row_s, mono_P, dot_match |
| row_r | r occurs only in Q'. mono_Q + row_r rule out conflicts | row_r, mono_Q, dot_match |
| col_c_P | col 0: translateM(d)=c, using col_d_Q | col_d_Q, col_c_P |
| col_c_Q | Q' ⊆ {•,r,d}, with no c. Vacuously true | sym_Q |
| col_d_P | P' ⊆ {•,s,c}, with no d. Vacuously true | sym_P |
| col_d_Q | col 0: translateM(c)=d, using col_c_P | col_c_P, col_d_Q |
