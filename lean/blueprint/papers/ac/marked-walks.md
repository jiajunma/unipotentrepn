# Bounding symmetric flag tables by walks

[AC companion](README.md) · [#614](https://github.com/jiajunma/unipotentrepn/issues/614) · [The input inequalities](real-flags.md) · [Application to real GL](real-linear.md)

This chapter is finite integer combinatorics. A walk records all the possible failures of the strict adjacent estimates. Its marks occur at the ends of the runs of equal sizes.

## RW1. The interval of a defect

Fix $c_1\ge\cdots\ge c_s>0$. Take a symmetric matrix $a$ of nonnegative integers with row sums $c_i$, padded by zero for all positive indices outside the list. Write $t_i=a_{ii}$. There is one bit $\sigma_i$ exactly when $t_i>0$. Put
$$
 \begin{aligned}
 P_{ij}&=\sum_{v\ge j}a_{iv},&
 T_{ij}&=\sum_{u\ge i}P_{uj},\\
 L_{ij}&=P_{i,j+1}-P_{i+1,j},&
 D_{ij}&=T_{i,j+1}-T_{i+1,j}.
 \end{aligned}
$$
Assume $L_{ij}\ge0$ for $j<i$ or $j>i+1$, and
$$
        L_{ii}=L_{i,i+1}\ge-1 .
$$
Equality to $-1$ requires $t_i,t_{i+1}>0$ and prescribes the sum modulo two of their two bits as a function of $a$. These are precisely the conditions needed from (RO6), with prescribed value $1+a_{i,i+1}$ modulo two in that application. Padding satisfies the inequalities for the extra indices.

The array $D$ is skew and $L_{ij}=D_{ij}-D_{i+1,j}$. In particular if $i>j$ then
$$
       0\le D_{ij}=\sum_{k\ge i}L_{kj}
        \le D_{j+1,j}=-L_{jj}\le1 .
$$
Throughout this lower triangle the values decrease weakly with $i$ and increase weakly with $j$ up to $j=i-1$. Indeed for $j+1<i$ the latter difference is $L_{j,i}\ge0$ by skewness. Thus if $D_{ij}=1$ all nonsingleton subintervals of $[j,i]$ also have value one. Define
$$
       l_j=\max\big(\{j\}\cup\{i>j:D_{ij}=1\}\big),\qquad
       \tau_j=j+l_j .
$$
The endpoints $l_j$ are weakly increasing. If $l_j\ge j+2$ use the shorter interval beginning at $j+1$, and otherwise use $l_{j+1}\ge j+1$. Also $l_j\le s$ for $j\le s$ and $l_j=j$ for $j>s$. The integers $\tau_j$ are strictly increasing, at least $2j$, and equal $2j$ eventually.

Starting at zero, take one step for each positive integer $v$, down at the times $\tau_j$ and up otherwise. The height
$$
                     H_v=v-2\#\{j:\tau_j\le v\}
$$
is nonnegative, vanishes at $2s$, and alternates between one and zero thereafter. The walk determines $D$. Moreover
$$
              H_{2i}>0
             \quad\Longleftrightarrow\quad l_i>i
             \quad\Longleftrightarrow\quad L_{ii}=-1 .
 \tag{RW1}
$$
Indeed all down times from index $i+1$ onward exceed $2i$, so the first $i$ down steps have all occurred by $2i$ exactly when $\tau_i=2i$.

## RW2. Where a peak can occur

Set $c_v=0$ for $v>s$, $d_v=c_v-c_{v+1}$ and mark the times $v$ at which $d_v>0$. Let $q_v$ be the number of down times strictly before $v$. For $i\ge j$, $v=i+j-1$, moving to the first column along the antidiagonal gives
$$
    T_{ij}=T_{v,1}+\sum_{b=1}^{j-1}D_{v-b,b}
          =\sum_{h\ge v}c_h+\max(0,j-1-q_v).
 \tag{RW2}
$$
In fact $v-b>b$ in this range and the summand is one exactly when $\tau_b\ge v$. Thus $T$, and hence $a$ by taking differences, is recovered from $c$ and the walk.

For $i>j$ the four differences give
$$
 a_{ij}=d_v+
   [\exists k<j:\tau_k=v]-
   [\exists h\le j:\tau_h=v+1].
 \tag{RW3}
$$
Here brackets take values zero and one. The first correction is the drop of $\max(0,j-1-q_v)$ on changing $v$ to $v+1$. The second subtracts the drop of $\max(0,j-q_{v+1})$ on changing $v+1$ to $v+2$. On the diagonal $v=2i-1$ one has instead
$$
         t_i=d_v+1+
          [\exists k:\tau_k=v]-[\exists k:\tau_k=v+1].
 \tag{RW4}
$$
Indeed $T_{ii}-2T_{i+1,i}+T_{i+1,i+1}$ has corrections with arguments $i-1-q_v,i-1-q_{v+1},i-q_{v+2}$, all nonnegative since $\tau_h\ge2h$.

A peak at time $v$ is an up step followed by a down step. If $v+1=\tau_j$ then its height is $l_j-j+1$. When this is at least two, take $i=l_j>j$ in (RW3). The first correction is zero and the second is one. Hence $d_v\ge1$ by nonnegativity of $a_{ij}$. **Every peak of height at least two is marked.**

## RW3. Where a bit can occur

Split the first $2s$ steps into excursions between consecutive zeros. Both ends of each excursion are even. Regard vertex $i$ as the pair of steps $2i-1,2i$, and join $i$ to $i+1$ when $H_{2i}>0$. Each component is an excursion by (RW1).

In a component with at least two vertices every vertex has a bit. Each edge prescribes the sum of its bits. The first bit therefore determines all the others by moving along the component. Its excursion has height at least two somewhere and hence contains a marked peak by RW2. For an isolated vertex $i$ the down step is at $2i$ and there is no down step at $2i-1$. Formula (RW4) now gives $t_i=d_{2i-1}$. There is a bit exactly when its height-one peak is marked.

It follows that we have an injection into walks as above with **one** freely recorded bit per excursion containing a marked peak. On a longer excursion use the first bit, and on an isolated marked peak use its own bit. To recover, first read the entire walk to obtain $a$ by RW2, then use the prescribed sums along the edges. A height-one peak always forms an entire excursion, since the step before its top starts at zero.

## RW4. A factor per run

Count the larger set of all nonnegative walks with the tail of RW1, with every peak of height at least two marked, and the bits of RW3. If the list is empty the result is one. Otherwise the last mark is $s$. After time $s$ the walk must go down to zero and then make only unmarked height-one excursions. Indeed any turn from up to down after $s$ must be at height one, and the walk eventually returns to zero. This forced continuation is possible from every attained height at $s$, since it is at most $s$ and of the same parity. In particular it returns by $2s$.

Process the successive runs of equal $c$ from left to right. A run consists of $m$ steps up to and including its marked end, with no internal marks. Let $h$ be the entering height. When $h>0$ its excursion already has its bit, by the rule below. A turn from up to down strictly inside this run can only be a height-one excursion, with no bit.

* If $h\ge m$, take $d=0,\ldots,m$ initial down steps and then only up steps. These are all $m+1$ possibilities. Reaching zero can happen only at the end, so no new bit occurs.
* If $h<m$, there are $h$ possibilities with $d<h$ initial down steps followed by up steps, staying positive. Otherwise take the first $h$ steps down to zero. In the remaining $m-h$ steps take $p$ unmarked two-step excursions followed by a final rise of length $b=m-h-2p\ge0$. For $b=0$ there is just one choice. For each $b>0$ there are two choices. Indeed that rise begins a new excursion whose first peak is at the marked endpoint or later. If later it has height at least two and is necessarily marked. Assign the bit now. Conversely no other choice can be made before the end of the run. Summing over $p$ gives $m-h+1$ by separating the parities of $m-h$.

These rules are reversible, since initial down steps, complete internal excursions and a final rise are read from the segment itself. A bit charged at the start of a rise belongs to precisely the excursion it starts. One can always complete a chosen prefix at a mark by descending to zero and then alternating, choosing bits at any further marked peaks. Thus the number of choices for a run is $m+1$ independently of the entering state. With $m_b=\#\{i:c_i=b\}$ we have proved the bound
$$
        \#\{(a,\sigma)\text{ satisfying RW1}\}
                   \ \le\ \prod_{b>0}(m_b+1).
 \tag{RW5}
$$
The product uses only the nonzero multiplicities. For two separate parity lists the products multiply to the same formula for their union.

For example at $c=(1,1)$, time two is the sole mark. Returning to zero there gives two unmarked excursions and the table with $a_{12}=1$. Rising to two gives one longer excursion and the diagonal table with two opposite bits, for a total of three choices. At $c=(3,1,1)$ the marks at one and three give a bound of six. At $(3,2,2,1)$ the odd and even lists give factors four and three. For [#614](https://github.com/jiajunma/unipotentrepn/issues/614) the proposed declarations are `BMSZ.AC.RealLinear.interval_table`, `peak_walk`, `excursion_bits` and `table_count_le`. One can use words of length $2s$ with zero-padded sums, extending by the fixed two-step tail only when computing a final difference.
