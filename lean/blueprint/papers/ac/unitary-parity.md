# The half trace detects the paired bad rows

[AC companion](README.md) · [#562](https://github.com/jiajunma/unipotentrepn/issues/562) · [#551](https://github.com/jiajunma/unipotentrepn/issues/551) · [Counting v4 (2.6)–(2.7) and Lemma 7.6](https://arxiv.org/pdf/2205.05266v4#page=51) · [The finite split](../../../CombUnipotent/CountingProof/AParity.lean)

The [finite chain calculation](../../../CombUnipotent/Analytic/UnitarySignedConditions.lean) for [#676](https://github.com/jiajunma/unipotentrepn/issues/676) proves both signed formulas and the parity and signature tests. The [matrix comparison](https://github.com/jiajunma/unipotentrepn/issues/684), integration of the line and detection on a packet are separate steps.

Let $N=p+q$ and let $\delta$ be zero for $\mathrm U(p,q)$ and one for the genuine sector of its determinant cover. Write $c_1\ge\cdots\ge c_s>0$ for the rows of the **dual** partition, hence the columns of the orbit at which we compute the cycle. Pad by zeros. A positive height is good if it equals $N+\delta$ modulo two. Use the generator signs of [A2](linear.md#a2-the-nilpotent-orbits-on-the-slice), identifying $+,-$ with $1,-1$. Write
$$
     m_j=c_j-c_{j+1}=m_j^++m_j^- .
$$
Fix any signed orbit of this shape. It admits a line with (RT) in the specified sector if and only if each bad height has **even multiplicity** among the $c_i$. The test is independent of the signs. The line itself can depend on the signs.

## UJ1. The primitive exponent

Let $x$ be the odd chain operator. The matrix stabilizer Lie algebra consists of the grade-preserving maps commuting with $x$. From one generator of length $d$ and sign $\sigma$ to a chain of length $l$ and generator sign $\tau$, the number of allowed coefficients is
$$
      B_{d\sigma,l\tau}
      =\#\{ k:\ \max(0,l-d)\le k<l,\ (-1)^k=\sigma\tau\}.
$$
Indeed the image of the generator is a sum of $x^k$ times the target generator, with $x^d$ zero on each term. On the first diagonal matrix unit of a nonempty primitive block $(d,\sigma)$ the trace of the adjoint is
$$
 T_d^\sigma=\sum_{l,\tau}m_l^\tau
                     (B_{l\tau,d\sigma}-B_{d\sigma,l\tau}).
 \tag{UJ1}
$$
The target contributes positive weight and the source negative weight, with both contributions counted on its own block. Both intervals have length $\min(d,l)$. For even minimum their sign counts agree. For odd minimum the excess is determined by the starting parity, which differs only when the larger length is even. Thus
$$
 T_d^\sigma=
 \begin{cases}
 -\sigma\displaystyle\sum_{l<d,\ l\ \mathrm{odd}}(m_l^+-m_l^-)
                                      & d\ \mathrm{even},\\
 \phantom{-}\sigma\displaystyle\sum_{l>d,\ l\ \mathrm{even}}(m_l^+-m_l^-)
                                      & d\ \mathrm{odd}.
 \end{cases}
 \tag{UJ2}
$$
For instance a $+$ generator of length two maps to a $+$ generator of length one, and that reverse map is forbidden by the sign. This pair contributes $-1$ at the length-two unit.

Let $h_d^\sigma$ denote the action of a matrix stabilizer element on the corresponding primitive space, identified with its bottom space by $x^{d-1}$. The determinant on the full space restricts to $\prod_{d,\sigma}(\det h_d^\sigma)^d$ by the weight filtration in [RT3](open-parameters.md#rt3-primitive-characters-in-type-a-and-on-the-covers). The actual candidate is
$$
        \mathscr L_x(h,z)
            =z^\delta
              \prod_{m_d^\sigma>0}
                (\det h_d^\sigma)^{(T_d^\sigma-\delta d)/2}.
 \tag{UJ3}
$$
Omit the first factor in the linear case. The $d/2$ comes from differentiating $z^2=\det h$ at that unit. After removing this ambient character one needs exactly integral exponents on the **matrix** factors. RT3 proves necessity, sufficiency and uniqueness, including triviality of the remaining action on the unipotent kernel. For bottom labels instead of generator labels exchange the signs at every even length before applying (UJ2).

## UJ2. A test at the jumps

Work in $\mathbf Z/2$. Put
$$
   u_j=\sum_{l\le j,\ l\ \mathrm{odd}}m_l,\qquad
   v_j=\delta+\sum_{l>j,\ l\ \mathrm{even}}m_l .
$$
A jump $d$ means $m_d>0$. By (UJ2)–(UJ3) the test at a jump is
$$
       u_d=0\quad(d\ \mathrm{even}),\qquad
       v_d=0\quad(d\ \mathrm{odd}).
 \tag{UJ4}
$$
The indicated component does not change at that jump. Include the initial index zero as an even checkpoint with $u_0=0$. For consecutive checkpoints $j<d$ the positive run
$$
     c_{j+1}=\cdots=c_d
$$
is a maximal run of one height. Since $N=\sum_l l m_l$ and $c_{j+1}=\sum_{l>j}m_l$, its bad parity indicator is
$$
              c_{j+1}+N+\delta=u_j+v_j .
$$
If (UJ4) holds and $d-j$ is odd, the two checkpoints have opposite parities. One component vanishes at $j$ and the other at $d$. The latter component already has its value at $j$, so both vanish there. Thus every odd run is good.

Conversely, suppose every odd run is good. Induct on the checkpoints from zero. If $d-j$ is even, the component required at $d$ is the same one as at $j$ and has not changed. If $d-j$ is odd then $u_j=v_j$, hence both vanish by the previous test. The component required at $d$ stays zero. This proves (UJ4). Every height occurs in one run since the list is sorted. The result is precisely `BMSZ.TypeA.Paired` at `required` in [AParity](../../../CombUnipotent/CountingProof/AParity.lean). To recover (2.6), retain the good list and halve the multiplicity of every remaining height. Multiset union recovers the input and determines these two sorted lists uniquely.

## UJ3. Nonemptiness in the packet and in the slice

A nonzero pair module in the packet has the character with strings $\rho_{c_i}$ and is killed by the ideal of [PB3](mixed-pbw.md#pb3-the-kernel-flag-in-type-a). Its top cycle is nonzero by [A6](linear.md#a6-detection-on-the-actual-modules). By [RT1–RT3](open-parameters.md) at least one signed orbit admits the line just tested. For a smooth member apply this to its compact-finite vectors, which are nonzero by density [AS3](smooth.md#as3-closures-subquotients-and-the-graph). Consequently UJ2 proves Lemma 7.6. In particular if $N$ is odd and $\delta=1$, all odd heights would be bad and would have to occur in pairs, contradicting their total parity.

Independently of the character, a signed orbit of this shape exists just when
$$
                   |p-q|\le o,\qquad o=\sum_{l\ \mathrm{odd}}m_l .
$$
Each odd row contributes its generator sign to the difference and each even row contributes zero. The parity of $p-q$ already agrees with $o$, so one may choose $(o+p-q)/2$ odd rows with positive generator and any signs at the even rows.

If UJ2 holds, let $b$ be the list of bad heights with multiplicities halved, $t=\sum b_i$, and $g$ the retained good list. Deleting the two copies of $b$ shortens row number $i$ of the transpose by $2\#\{j:b_j\ge i\}$. Thus $o$ is unchanged. In particular a signed point implies $p,q\ge t$, because $o\le N-2t$. Under these inequalities the same test with signature $(p-t,q-t)$ works for $g$. Equivalently one can shorten, discarding zero rows and keeping the generator sign on each surviving row. Ties before shortening have equal lengths in every summand. In reversing the procedure one may choose the order within tied rows of the smaller diagram and choose signs on rows created from zero. See [AI5](type-induction.md#ai5-column-insertion-and-the-signed-tests) for the full set of extensions. The test here detects pointwise admissibility. Counting distinct simple modules requires controlling which of these points occur together.

## UJ4. Small checks

* At $N=0$ the product is empty and (UJ3) retains exactly the chosen character of the zero group or its cover.
* For $c=(2,1)$ the rows have lengths $2,1$. The length-two equation sees one odd shorter row, so both sectors fail. In the linear case it is the unpaired height two that forbids a packet.
* For $c=(2,2)$ with $\delta=1$, all heights are bad and paired. Only signature $(2,2)$ works. There are three signed diagrams, from the two generators of length two. On each the line is $z/\prod_\sigma\det h_2^\sigma$, with the absent factors omitted. Its differential is zero. Its deck value is $-1$.
* For $c=(3,2,2,1)$ in the genuine sector take all generator signs positive. The lengths are $4,3,1$ and the signature is $(5,3)$. The three traces in that order are $-2,1,1$ and the three exponents after division by $z$ are $-3,-1,0$. This checks a nonzero differential at both parities.

For [#562](https://github.com/jiajunma/unipotentrepn/issues/562) use `BMSZ.AC.UnitaryAdmissibility.primitive_exponent`, `paired_bad_iff` and `lemma_7_6`. A short formal route is to count the two finite intervals in (UJ1), pass to the jump list in (UJ4), then apply `Paired.split`. The packet implication only needs one nonzero fibre, so this proof precedes any construction or upper count for mixed induction.
