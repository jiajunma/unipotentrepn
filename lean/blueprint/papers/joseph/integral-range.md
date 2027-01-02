# Descent of a group algebra element by its coefficients

[Counting v4, Proposition 3.22(a)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[One translated coefficient](integral-first.md) ·
[Task #890](https://github.com/jiajunma/unipotentrepn/issues/890)

## B27a. The image of the subgroup algebra

Let $K$ be any subgroup of $G$ and $\iota:K\to G$ the inclusion.
For $z\in\mathbf C G$ denote its finitely supported coefficient
function by $z_x$. Neither group needs to be finite in this step.

An element $z$ has a preimage under $\iota_*:\mathbf C K\to\mathbf C G$
if and only if $z_x=0$ at every $x\notin K$. In that case the preimage is
unique. Indeed $\iota_*$ on coefficient functions is pushforward along
the injection $\iota$. Its value at $\iota(h)$ is the input coefficient
at $h$, so it is injective. At any point outside the range the fibre is
empty and the sum is zero. Conversely restrict the coefficient function
to the subgroup. This is finitely supported since $\iota$ is injective.
Its pushforward agrees with $z$ at points of the subgroup and agrees by
vanishing everywhere else. This is the range criterion for pushforward
of finitely supported functions in Mathlib.

For any $u\in G$, the coefficient at $y$ of $[u^{-1}]z$ is $z_{uy}$
by convolution with a singleton. Consequently $[u^{-1}]z$ has a unique
preimage if and only if $z_x=0$ whenever $u^{-1}x\notin K$. For necessity
substitute $y=u^{-1}x$. For sufficiency substitute $x=uy$. The unique
preimage has coefficient $z_{u\iota(h)}$ at each $h\in K$.
This also covers $z=0$ and makes no choice of coset representatives.

## B27b. Apply the range test before choosing a degree

Return to the finite Weyl group of B27. In the Verma expansion
$c_u=\sum_x a(u,x)[x]$ evaluate the coefficient at $y$. It is
$\sum_x a(u,x)\delta_{x,y}=a(u,y)$ because the coefficient of a
singleton is supported at its index with value one there. The
hypotheses of Lemma 3.5 give $a(u,y)=0$ whenever $u^{-1}y$ is outside
the integral subgroup. B27a gives the unique preimage of
$[u^{-1}]c_u$, with precisely the coefficients displayed in B27.
This supplies the same element for the actions on all symmetric powers.
