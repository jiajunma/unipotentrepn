# Algorithm guide for `standalone.py`

The [specification](algorithm_spec.md) gives the formulas and exceptional cases. The
[program comparison](../lean/blueprint/src/chapters/original_programs.tex) links the
mathematical branches to their Lean proofs. The [paper corrections](../papers/BMSZ_combinatorial_corrections.md)
explain the changes to the published formulas. This guide describes the existing Python code.

## Choose the output first

| Desired result | Entry point | Interpretation |
|---|---|---|
| Columns of the special shape | `dpart_to_bipartition(dpart, rtype)` | Left and right column heights. See the empty D exception below. |
| Paintings of the special shape | `dpart2drc(dpart, rtype)` | Untagged column tuples, with the same empty D exception. |
| Shape for every selection | `dpart2Wrepns_with_wp(dpart, rtype)` | Dictionary from subsets of primitive indices to pairs of column lists stored as tuples. |
| Every painting and its extended parameter | `bijection, table = build_pbp_bijection(dpart, rtype)` | `table[wp]` is the selected-shape list. `bijection[drc]` gives `(special_drc, wp)`. Keep the B label separately. |
| Count for one selection, summed over signatures | `countPBP(dpart, rtype)` | B counts one label. Both labels give equal totals. |
| Count for a specified ordered signature | [`recursive.countunip`](../combunipotent/recursive.py#L278) | Read the appropriate coefficient or scalar and supply the remaining selection factor below. |
| Historical marked cycle | `compute_AC(special_drc, wp, gamma, cache=None)` | List of `(coefficient, ILS)` pairs. Use the special painting even when `wp` is nonempty. |

The two uses of a selection $w$ matter. In **Counting**, $w$ determines the shape on
which one paints. In **Construction**, one paints the special shape and carries
$w$ as separate data. The dictionary above converts between them and preserves
the ordered signature. Reading only the shapes of the two families does not give
the correspondence between their individual paintings.

## 1. Check the partition and enumerate shapes

Use positive dual row lengths $r_1\ge r_2\ge\cdots$ in weakly decreasing order.
`M` denotes $\widetilde C$. Mathematical rows below start at one, while the
primitive slot index $i$ starts at zero.

| Type | Positive rows | Total size | Rows of slot $i$ | Unpaired final row is primitive |
|---|---|---|---|---|
| B | even | even | $2i+2,2i+3$ | yes, if it starts a slot |
| M | even | even | $2i+1,2i+2$ | yes |
| C | odd | odd | $2i+1,2i+2$ | no |
| D | odd | even | $2i+2,2i+3$ | no |

A pair is primitive when the difference is **positive and even**, with missing
mathematical rows read as zero. `primitive_pairs` returns one-based row pairs.
`compute_PPidx` returns their slot indices. The latter pads with zero in B and M,
and with $-1$ in C and D, then tests $x>y\ge0$. This shortcut requires good parity.

B first places $r_1/2$ on the right. Nonempty D first places $(r_1+1)/2$ on
the left. Each remaining slot $(x,y)$ gives the following left and right
heights, using the padded second entry and discarding zero heights.

| Type | Slot unselected | Slot selected |
|---|---|---|
| B, M | $(x/2,y/2)$ | $(y/2,x/2)$ |
| C, D | $((y+1)/2,(x-1)/2)$ | $((x+1)/2,(y-1)/2)$ |

For $m$ primitive slots there are $2^m$ distinct ordered shapes. A terminal
odd row contributes only $(x-1)/2$ on the right, possibly zero. The valid
one-box C partition has an empty painting. The empty partition is invalid
for C. For empty D the special shape and painting are both empty. The direct
[helper](../standalone.py#L162) reads a missing `rows[0]` and raises `IndexError`.
Use the empty selection of `build_pbp_bijection` for that list. The count and
cycle routines have their own valid empty D bases.

## 2. Read and fill column words

A `drc` is `(drcL, drcR)`. Each side is a tuple of words read from top to bottom,
ordered from the leftmost column. `*` denotes a dot. The two diagrams must have
dots in exactly the same cells. Each layer cut in the order
$\bullet<s<r<c<d$ must be a Young diagram. Each row admits at most one $s$
and one $r$ across both sides, and each column at most one $c$ and one $d$.

The table follows the recursive calls **on the original sides**. The first
two calls remove bottom cells, the third removes a strip with at most one cell
per row, and the last fills the common dots and the remaining letter. The
deleted symbols are appended as the recursion returns.

| Type | Left letters | Right letters | First | Second | Third | Last |
|---|---|---|---|---|---|---|
| B± | `*c` | `*srd` | $d_R$ | $c_L$ | $r_R$ | $s_R$ |
| C | `*rcd` | `*s` | $d_L$ | $c_L$ | $s_R$ | $r_L$ |
| D | `*srcd` | `*` | $d_L$ | $c_L$ | $r_L$ | $s_L$ |
| M | `*sc` | `*rd` | $d_R$ | $c_L$ | $r_R$ | $s_L$ |

`verify_drc` can accept letters out of order. For ordinary Young shapes,
its tests together with weak top-to-bottom order in every column are
necessary and sufficient. The filling algorithm itself generates each legal
painting once.

## 3. Read the count

Count symbols on **both** diagrams, including both copies of each common dot.
Set $u=n_\bullet+2n_r+n_c+n_d$ and $v=n_\bullet+2n_s+n_c+n_d$.
The D signature is $(u,v)$, B⁺ gives $(u+1,v)$ and B⁻ gives $(u,v+1)$.
For C and M the signature is $(N,N)$, with $N$ the total number of cells
on both sides. `signature` and `compute_AC` require `'B+'` or `'B-'`.

Let $a_z$ count one selection at signature $z$, including **both** B labels.
The full combinatorial count is $2^m a_z$. Put $e=1$ if $(1,2)$ is primitive,
and zero otherwise.

- In B and D the coefficient of $p^a q^b$ in `countunip` is $a_{(a,b)}$.
  Multiply by $2^m$. Evaluation at $p=q=1$ sums over all signatures.
- In C and M the scalar from `countunip` is $2^e a_z$ at the unique
  balanced signature. Multiply by $2^{m-e}$.
- The B table in [`drc.py`](../combunipotent/drc.py#L907) chooses B⁺ for odd
  $u$ and B⁻ for even $u$. Its first coordinate is always even. For odd $a$,
  read column $(b,a)$ and sum over selections. No extra factor is needed
  after summing all rows of that column.

## 4. Descend and lift

`descent` drops the first right column in B or C and the first left column
in D or M. It redistributes dots and $s$, applies the B⁺ or D correction
when required, and returns the target label. M descends to B⁻ exactly when
the removed left word contains $c$. A selected C or M first pair requires
the inverse shape change **before** this step in the dictionary algorithm.

- Use the shape branch `descent(drc, gamma)`. Explicit `wp` tests index 1
  for $(2,3)$ in B⁺ and D, whose actual index is 0. The wrong test changes
  the answer on a family of valid D inputs.
- The corrected D exception checks the entire excess interval. For a tail
  classification use the [corrected word](algorithm_spec.md#5-orthogonal-tails).
  `compute_tail_symbol` can misread a maximum in B⁺ or D. Its test for $d$
  remains valid in the dictionary. Neither `countPBP` nor `compute_AC` calls it.
- `compute_AC` descends a **special** painting without passing `wp`, and
  updates the selection independently. On return, C and M may twist the
  source by the determinant before lifting. B and D may twist the result
  after lifting. Each recursive level applies its own rule.

The historical B-to-M exponent is $(p'-q'-1)/2$ in all branches. For the
corrected marking use $(p'-q'+1)/2$ with the source signature before
truncation. Equivalently, relabel each final ILS once by negating both
marks at lengths $3,5\bmod 8$ in B or $2,4\bmod 8$ in M. This preserves
all coefficients and underlying signed diagrams. See the
[full recursion and proof boundaries](algorithm_spec.md#8-associated-cycle-recursion).
