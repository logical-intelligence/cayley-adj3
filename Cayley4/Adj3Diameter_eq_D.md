### Journal-style proof of `Adj3Diameter_eq_D`

#### 0. Statement

Fix $n \in \mathbb{N}$ with $3 \le n$. Let $A_n$ be the alternating group on $\{0,1,\dots,n-1\}$. Let

- $c_i := (i \; i{+}1 \; i{+}2)$ for $i = 0, 1, \dots, n-3$,
- $\ell(\pi)$ be the minimal number of generators $c_i$ whose product equals $\pi \in A_n$,
- $\mathrm{diam}(n)$ be the maximum of $\ell(\pi)$ over $\pi \in A_n$,
- $D(n) := \left\lfloor \dfrac{n^2}{4} \right\rfloor$.

Then

**Theorem.** $\mathrm{diam}(n) = D(n)$.

In Lean, $\mathrm{diam}(n)$ is `Adj3Diameter n hn3`, $D(n)$ is `D n = n^2/4` (Nat division), and the theorem is `Adj3Diameter_eq_D`.

#### 1. Conventions and translation of Lean definitions

We identify `Fin n` with $\{0,\dots,n-1\}$. A permutation $\pi$ acts on positions, and we write it in "one-line notation" as the list $[\pi(0),\dots,\pi(n-1)]$.

- **Adjacent 3-cycles.** For $i \in \{0,\dots,n-3\}$, Lean defines
  `adj3Perm n hn i` $= (i \; i{+}1 \; i{+}2)$ (a 3-cycle on the consecutive positions).
  It is even, hence lies in $A_n$.

- **Words and evaluation.** A word is a finite sequence $w = (i_1,\dots,i_k)$ of indices in $\{0,\dots,n-3\}$.
  Its evaluation is

$$
\mathrm{Eval}(w) := c_{i_1} c_{i_2} \cdots c_{i_k} \in A_n,
$$

  which is `Adj3Eval n hn w` in Lean.

- **Word length metric.** For $\pi \in A_n$,

$$
\ell(\pi) := \min\{ k \mid \exists w \text{ with } |w|=k \text{ and } \mathrm{Eval}(w)=\pi \},
$$

  which is `Adj3Length n hn π` in Lean (defined as an infimum over the set of attainable lengths).

- **Diameter.** Since $A_n$ is finite, the supremum is a maximum:

$$
\mathrm{diam}(n) := \max_{\pi \in A_n} \ell(\pi),
$$

  which is `Adj3Diameter n hn3`.

The Lean proof of `Adj3Diameter_eq_D` is a two-line combination of the two inequalities; the substance is in the proofs of those inequalities. We now give a full mathematical proof of both.

#### 2. Upper bound: $\mathrm{diam}(n) \le D(n)$

It suffices to show: for every $\pi \in A_n$, $\ell(\pi) \le D(n)$.

##### 2.1. A useful identity for $D(n)$

We will repeatedly reduce from $n$ to $n-2$. The key arithmetic identity is:

**Lemma 2.1 (recurrence for $D$).** If $n \ge 3$, then

$$
D(n) = (n-1) + D(n-2).
$$

This is `D_recurrence`. Concretely, writing $n=2m$ or $n=2m+1$,

$$
D(2m)=m^2,\qquad D(2m+1)=m(m+1),
$$

and the recurrence follows immediately.

##### 2.2. Tracking the last two values and "routing" them to the end

Given a permutation $\rho \in S_n$, define the position of a value $x$ to be

$$
\mathrm{pos}_\rho(x) := \rho^{-1}(x).
$$

This is exactly `posOf n ρ x = ρ.symm x` in Lean.

For $\rho \in S_n$, define its **tail state**

$$
\mathrm{tail}(\rho) := \big(\mathrm{pos}_\rho(n-2),\ \mathrm{pos}_\rho(n-1)\big) \in \{0,\dots,n-1\}^2.
$$

This is `tail2State`.

Let $w$ be a word with $\sigma := \mathrm{Eval}(w)$. Right-multiplication by $\sigma$ transforms positions by applying $\sigma^{-1}$:

$$
\mathrm{tail}(\rho\sigma) = \big(\sigma^{-1}(\mathrm{pos}_\rho(n-2)),\ \sigma^{-1}(\mathrm{pos}_\rho(n-1))\big).
$$

This is precisely why Lean's `Tail2Eval` uses `(Adj3Eval … w).symm`.

It is convenient to name this induced action on pairs: for a word $w$ and positions $a,b \in \{0,\dots,n-1\}$, define

$$
\mathrm{TailEval}(w,a,b) := \big((\mathrm{Eval}(w))^{-1}(a),\ (\mathrm{Eval}(w))^{-1}(b)\big).
$$

This matches Lean's `Tail2Eval n hn3 w a b`.

Let the **target tail state** be

$$
T := (n-2,\ n-1),
$$

meaning the values $n-2$ and $n-1$ are already in the last two positions.

The next lemma is the heart of the "sort" upper bound.

**Lemma 2.2 (routing the tail, non-exceptional case).**  
Assume $n \ge 4$. Let $(a,b)$ be distinct positions and assume $(a,b) \ne (1,0)$.
Then there exists a word $W$ such that

$$
\mathrm{TailEval}(W,a,b)=T
$$

and $|W| \le n-1$.

This is `Route_exists_le_of_ne_bad` (together with the definitions `Tail2Eval` and `Tail2Target3`).

**Proof (algorithmic, matching the formalization).**  
One defines an explicit nonnegative integer "distance-to-target" $d(a,b)$ (Lean: `tail2_dFormula n a b`) as follows.
Let

$$
t(a,b) := (n-1-b) + (n-1-a),
$$

and $s(a,b) := t(a,b)$ if $a > b$, or $s(a,b) := t(a,b) - 1$ if $a < b$ (this is `tail2_s`). Define

$$
m(a,b) := \left\lceil \frac{s(a,b)}{2} \right\rceil
$$

(in Lean, $m = (s+1)/2$ with Nat division). Finally, define $d(a,b) := m(a,b) + \epsilon(a,b)$, where $\epsilon(a,b) \in \{0,1\}$ is a parity-correction bit: $\epsilon = 0$ iff $s(a,b)$ is even and $b \equiv n-1 \pmod{2}$; otherwise $\epsilon = 1$. This is exactly `tail2_dFormula`.

One proves:

- **(i) $d(a,b)=0$ iff $(a,b)=T$** (Lean: `tail2_dFormula_eq_zero_iff_eq_target`);
- **(ii) if $(a,b)\ne T$ then there exists some adjacent 3-cycle $c_i$ such that
  $d(c_i^{-1}(a),c_i^{-1}(b)) < d(a,b)$** (Lean: `tail2_dFormula_decrease_exists`, proved by a case split on $b\in\{n-1,n-2,\le n-3\}$);

From (i)–(ii), strong induction on $d$ produces a word $w$ with $\mathrm{TailEval}(w,a,b)=T$ and $|w|\le d(a,b)$ (Lean: `tail2_dFormula_exists_word_le_target`), hence the minimal routing length satisfies `Tail2Length ≤ d` (Lean: `Tail2Length_le_dFormula`).

To get the uniform bound $\le n-1$ when $(a,b)\ne(1,0)$, the development bounds $s(a,b)\le 2n-4$ by a short case split on whether $b=0$. The excluded case $(1,0)$ is used precisely when $b=0$: it forces $a\ge 2$, improving the trivial bound. Then $(s+1)/2\le n-2$ and the parity-correction bit is $\le 1$, so $d(a,b)\le n-1$ and therefore `Tail2Length ≤ n-1` (Lean: `Tail2Length_le_pred_of_ne_bad`). Finally, `Route_exists_le_of_ne_bad` extracts an actual word attaining this length bound. ∎

##### 2.3. Reduction from $n$ to $n-2$ once the tail is fixed

Suppose $\rho \in S_n$ has $\mathrm{tail}(\rho)=T$. Then $\rho(n-2)=n-2$ and $\rho(n-1)=n-1$, i.e. it fixes the last two positions. Lean packages this as the predicate `FixesLastTwo`.

**Lemma 2.3 (restricting to $n-2$).**  
If $\rho$ fixes the last two positions, then there is a unique $\sigma \in S_{n-2}$ such that $\rho$ acts like $\sigma$ on $\{0,\dots,n-3\}$ and fixes $n-2,n-1$.  
Equivalently, $\rho$ lies in the image of the natural embedding $S_{n-2}\hookrightarrow S_n$ that fixes the last two points.

This is `FixesLastTwo_exists_extendSub2Hom`.

Moreover, if $\rho\in A_n$, then the restricted $\sigma$ lies in $A_{n-2}$ (Lean: `FixesLastTwo_exists_extendSub2Hom_alt`).

##### 2.4. The sorting theorem (proved by strong induction on $n$)

The Lean development proves a slightly stronger statement by simultaneous induction (file `SortPair_exists.lean`), because an exceptional configuration forces one to temporarily reason about odd permutations.

Define the adjacent transposition $s_j := (j \; j{+}1)$ for $j=0,\dots,n-2$; in Lean this is `adjSwap`.

**Theorem 2.4 (even/odd sorting bounds; `SortPair_exists`).**  
For every $n\ge 3$, the following hold:

- **$(E_n)$** If $\pi\in A_n$, then there exists a word $w$ of adjacent 3-cycles such that
  $\pi \cdot \mathrm{Eval}(w) = 1$ and $|w| \le D(n)$.
- **$(O_n)$** If $\tau\notin A_n$ (i.e. $\tau$ is odd), then there exist words $\alpha,\beta$ of adjacent 3-cycles and an adjacent transposition $s_j$ such that
  $\tau \cdot \mathrm{Eval}(\alpha) \cdot s_j \cdot \mathrm{Eval}(\beta) = 1$ and $|\alpha| + |\beta| \le D(n) - 1$.

In Lean, $(E_n)$ is the first conjunct of `SortPair_exists`, and $(O_n)$ is the second conjunct, with the bound expressed using `D' n = D n - 1`.

**Proof (strong induction on $n$; outline matching the formalization).**

- **Base cases $n=3,4$.** These are verified directly in the development (`SortPair_exists_base3`, `SortPair_exists_base4`). For a paper proof, one can enumerate $A_3$ and $A_4$ and check the required bounds explicitly.

- **Inductive step $n\ge 5$.** Assume $(E_{n-2})$ and $(O_{n-2})$.

  - **Proof of $(E_n)$ (even permutations).** Let $\pi\in A_n$ and write $\mathrm{tail}(\pi)=(a,b)$.

    - **Good tail:** If $(a,b)\ne(1,0)$, apply Lemma 2.2 to obtain a routing word $W$ with $|W|\le n-1$ such that $\mathrm{tail}(\pi \cdot \mathrm{Eval}(W))=T$. Let $\rho := \pi \cdot \mathrm{Eval}(W)$.
      Then $\rho$ fixes the last two positions, so by Lemma 2.3 it comes from some $\sigma\in A_{n-2}$. Apply $(E_{n-2})$ to $\sigma$ to obtain a word $w_2$ of length $\le D(n-2)$ sorting $\sigma$, and lift it to a word on $n$ (Lean: `liftWordSub2`) so it acts on the first $n-2$ positions and fixes the last two.
      Then $\rho$ is sorted by the lifted word, hence $\pi$ is sorted by $W$ followed by that lift. Using Lemma 2.1, $|W| + |w_2| \le (n - 1) + D(n - 2) = D(n)$.

    - **Exceptional tail $(a,b)=(1,0)$:** This is the sole configuration excluded from Lemma 2.2. The formalization handles it by a different reduction:

      1. **Decomposition of the bad prefix.**  
      In Lean, the bad tail condition `tail2State … π = (1,0)` is first rewritten as a concrete prefix condition: $\pi(0)=n-1$ and $\pi(1)=n-2$ (Lean: `tail2State_eq_bad_iff_prefix`).  
      Define the fixed permutation $B_n$ as the composition of the swap $(n{-}2 \; n{-}1)$ with subtraction by 2 mod $n$, i.e. `badBase n = swap (n-2) (n-1) * addRight (-2)`. Then $B_n(0)=n-1$ and $B_n(1)=n-2$, and $B_n$ is odd (`badBase_sign` gives sign $-1$).  
      Setting $\pi_0 := B_n^{-1}\pi$, we get that $\pi_0$ fixes $0$ and $1$. Any permutation fixing the first two points is uniquely of the form $\iota^{+}(\tau)$ for some $\tau\in S_{n-2}$ (Lean: `FixesFirstTwo_exists_extendAdd2Hom`, where $\iota^{+}$ is `extendAdd2Hom`). Thus $\pi = B_n \cdot \iota^{+}(\tau)$.  
      Parity is tracked by `sign_extendAdd2Hom`: since $\pi$ is even and $B_n$ is odd, $\tau$ must be odd. This is exactly `badPrefix_exists_tail_not_alternating`.

      2. **Sort the odd $\tau$ up to one adjacent swap.** Apply the inductive hypothesis $(O_{n-2})$ to $\tau$. We obtain words $\alpha,\beta$ (adjacent 3-cycles on $n-2$) and an adjacent transposition $s$ (on $n-2$) such that $\tau \cdot \mathrm{Eval}(\alpha) \cdot s \cdot \mathrm{Eval}(\beta) = 1$ with $|\alpha| + |\beta| \le D(n - 2) - 1$. Let $\tau' := \tau \cdot \mathrm{Eval}(\alpha)$ (still odd).

      3. **A gadget of length $n$ that implements the needed swap and changes embeddings.**  
      Lean constructs an explicit word $g$ of length $n$ (`GadgetGWordNat`; existence packaged as `GadgetG_exists`) whose evaluation satisfies:
      - $|g|=n$,
      - $\mathrm{Eval}(g)(n-2)=1$ and $\mathrm{Eval}(g)(n-1)=0$,
      - for each $j<n-2$, $\mathrm{Eval}(g)(j)=j+2$ except that it swaps the images of the two adjacent indices $s$ and $s+1$:
        $\mathrm{Eval}(g)(s)=s+3$ and $\mathrm{Eval}(g)(s+1)=s+2$ (Lean: `gadgetIdxVal` / `gadgetIdx`).
      With this gadget one proves the key identity (Lean: `badBase_extendAdd2Hom_mul_gadget`): $(B_n \cdot \iota^{+}(\tau')) \cdot \mathrm{Eval}(g) = \iota^{-}(\tau' \cdot s_t)$, where $\iota^{-}$ is the embedding fixing the last two points (`extendSub2Hom`) and $s_t$ is the adjacent transposition in $S_{n-2}$ at the same index $t$.

      4. **Finish using $\beta$.** From $\tau' \cdot s_t \cdot \mathrm{Eval}(\beta) = 1$, lifting $\beta$ through $\iota^{-}$ (Lean: `liftWordSub2`) sorts the right-hand side. Thus $\pi$ is sorted by the concatenated word $w := \mathrm{shift}(\alpha) \cdot g \cdot \mathrm{lift}(\beta)$, where `shiftWordAdd2` realizes $\iota^{+}$ on words and `liftWordSub2` realizes $\iota^{-}$ on words. The length is $|w| = |\alpha| + n + |\beta| \le n + (D(n-2)-1) = D(n)$, using the arithmetic identity $n + (D(n-2)-1)=D(n)$ valid for $n\ge 5$ (Lean: `D'_sub2_add_n_eq_D`).

    This completes $(E_n)$.

  - **Proof of $(O_n)$ (odd permutations).** This is also proved in `SortPair_exists` because it is needed for the exceptional even case above. The argument again analyzes the tail state $\mathrm{tail}(\tau)$, routes it to $T$, reduces to $n-2$, and uses the inductive hypotheses. The two key additional ingredients are:

    - In the *bad tail* case for an odd permutation, we are allowed one adjacent transposition. Multiplying by an appropriate adjacent swap immediately changes the bad tail $(1,0)$ into a "good" tail $(0,1)$ when $n$ is even or $(2,0)$ when $n$ is odd (Lean: `tail2State_mul_adjSwap0_of_bad`, `tail2State_mul_adjSwap1_of_bad`). These specific tails have routing words of length $\le n-2$ (Lean: `Route_exists_le_pair01`, `Route_exists_le_pair20`), and the length accounting uses the identity $D(n) - 1 = (n - 2) + D(n - 2)$ for $n\ge 5$ (Lean: `D'_eq_sub2_add_D_sub2`).

    - In the non-bad tail case, routing takes $\le n-1$ steps and reduction to $n-2$ preserves oddness; the remaining work is handled by $(O_{n-2})$. The final length bound uses the recurrence for $D(n)-1$ (Lean: `D'_recurrence`).

This completes the induction. ∎

##### 2.5. Deduction of the diameter upper bound

The even clause $(E_n)$ is phrased as a **sorting statement**: it produces a word $w$ such that $\pi \cdot \mathrm{Eval}(w) = 1$, i.e. $\mathrm{Eval}(w)=\pi^{-1}$.

To obtain a word that evaluates to $\pi$ (as required by the definition of $\ell(\pi)$), apply $(E_n)$ to $\pi^{-1}\in A_n$. We then get a word $w$ with

$$
\pi^{-1} \cdot \mathrm{Eval}(w) = 1
$$

and $|w|\le D(n)$. Multiplying on the left by $\pi$ yields $\mathrm{Eval}(w)=\pi$, hence $\ell(\pi)\le |w|\le D(n)$.

Taking the maximum over $\pi\in A_n$ gives $\mathrm{diam}(n)\le D(n)$. This is exactly `Adj3Diameter_le_D_via_sort`.

#### 3. Lower bound: $D(n) \le \mathrm{diam}(n)$

We now exhibit an even permutation that provably needs at least $D(n)$ adjacent 3-cycles. The key tool is a potential function that increases by at most 1 per generator step.

##### 3.1. Inversions and the potential $\Phi$

For $\pi\in S_n$ and $j\in\{0,\dots,n-1\}$, define the **left inversion count at $j$** by

$$
L_j(\pi) := |\{ i < j \mid \pi(i) > \pi(j) \}|.
$$

This is exactly `leftInvCount n π j`.

We will repeatedly use the “half-ceiling” function
$$
\left\lceil \frac{t}{2}\right\rceil
$$
on natural numbers $t$ (in Lean this is `ceilHalf t`, implemented as Nat division $(t+1)/2$).

Define the **potential**

$$
\Phi(\pi) := \sum_{j=0}^{n-1} \left\lceil \dfrac{L_j(\pi)}{2}\right\rceil,
$$

which is `potential n π`.

##### 3.2. One generator step increases $\Phi$ by at most 1

**Lemma 3.1 (one-step inequality; `potential_step`).**  
For any $\pi\in S_n$ and any generator $c_i$,

$$
\Phi(\pi c_i) \le \Phi(\pi) + 1.
$$

**Proof (locality and a ceiling inequality).**  
Write $a=i$, $b=i+1$, $c=i+2$, and $\tau=c_i$. The 3-cycle $\tau$ only permutes the three positions $a,b,c$ and fixes all others. For each $j$, compare the inversion set
$S_j(\sigma):=\{x<j\mid \sigma(x)>\sigma(j)\}$ (so $L_j(\sigma)=|S_j(\sigma)|$).
The Lean proof establishes a pointwise bound of the form

$$
\left\lceil \frac{L_j(\pi\tau)}{2}\right\rceil
\le
\left\lceil \frac{L_{\tau(j)}(\pi)}{2}\right\rceil + \delta_j,
$$

where $\delta_j = 1$ if $j = c$ and $\delta_j = 0$ otherwise. Concretely (`potential_step`), one proves:

- **$j=a$:** since every $x<a$ is fixed by $\tau$ and $\tau(a)=b$, we have $S_a(\pi\tau)\subseteq S_b(\pi)$, hence $L_a(\pi\tau)\le L_b(\pi)$.
- **$j=b$:** the map $x \to \tau(x)$ injects $S_b(\pi\tau)$ into $S_c(\pi)$, hence $L_b(\pi\tau)\le L_c(\pi)$.
- **$j=c$:** one shows $S_c(\pi\tau)\subseteq S_a(\pi)\cup\{a,b\}$, so $L_c(\pi\tau)\le L_a(\pi)+2$; then use $\lceil (x+2)/2 \rceil \le \lceil x/2 \rceil + 1$.
- **$j\notin\{a,b,c\}$:** necessarily $j<a$ or $j>c$, and in either case $\tau$ induces a bijection on the relevant inversion sets, so $L_j(\pi\tau)=L_j(\pi)$.

Summing this pointwise inequality over all $j$ and using that $\tau$ is a bijection on indices gives
$\Phi(\pi\tau)\le \Phi(\pi)+1$. This is exactly what `potential_step` formalizes. ∎

##### 3.3. Potential is a lower bound on word length

Starting from the identity and applying Lemma 3.1 along a word $w$ of length $|w|$ yields:

**Lemma 3.2 (`potential_eval_le_length`).** For every word $w$,

$$
\Phi(\mathrm{Eval}(w)) \le |w|.
$$

Consequently, if $\mathrm{Eval}(w)=\pi$, then $|w|\ge \Phi(\pi)$, and therefore the *minimal* word length satisfies:

**Lemma 3.3 (`Adj3Length_ge_potential`).** If $\pi$ is reachable by some word (in particular, for $\pi\in A_n$),

$$
\Phi(\pi) \le \ell(\pi).
$$

(For $\pi\in A_n$, reachability is provided by the sorting theorem in Section 2: apply $(E_n)$ to $\pi^{-1}$ to produce a word evaluating to $\pi$.)

##### 3.4. An even permutation with $\Phi = D(n)$

Let $r$ be the reverse permutation $r(j)=n-1-j$ (Lean: `Fin.revPerm`). It is strictly decreasing, hence for each $j$, every $i<j$ contributes an inversion:

$$
L_j(r) = j.
$$

Therefore

$$
\Phi(r) = \sum_{j=0}^{n-1} \left\lceil \dfrac{j}{2}\right\rceil.
$$

**Lemma 3.4 (`sum_range_ceilHalf`, `potential_revPerm`).**

$$
\sum_{j=0}^{n-1} \left\lceil \dfrac{j}{2}\right\rceil = D(n) = \left\lfloor \dfrac{n^2}{4}\right\rfloor,
$$

so $\Phi(r)=D(n)$.

If $r\in A_n$ we are done. If $r$ is odd, multiply by the transposition $(1 \; 2)$ (Lean: `swap12`), obtaining an even permutation $r \cdot (1 \; 2)$. The development proves that this does not change the potential:

**Lemma 3.5 (`potential_revPerm_mul_swap12`).** If $n\ge 3$, then

$$
\Phi(r \cdot (1 \; 2)) = \Phi(r) = D(n).
$$

Combining these facts, we obtain:

**Lemma 3.6 (`exists_alt_potential_eq_floor`).**  
There exists $g\in A_n$ such that $\Phi(g)=D(n)$.

##### 3.5. Conclude the lower bound

Take $g\in A_n$ with $\Phi(g)=D(n)$. By Lemma 3.3,

$$
D(n)=\Phi(g)\le \ell(g)\le \mathrm{diam}(n),
$$

so $D(n)\le \mathrm{diam}(n)$. This is `Adj3Diameter_ge_D_via_potential`.

#### 4. Conclusion: equality

From Sections 2 and 3 we have

$$
\mathrm{diam}(n)\le D(n)\quad\text{and}\quad D(n)\le \mathrm{diam}(n).
$$

Hence $\mathrm{diam}(n)=D(n)$. In Lean this is `le_antisymm` applied to
`Adj3Diameter_le_D_via_sort` and `Adj3Diameter_ge_D_via_potential`, i.e. the proof in `Adj3Diameter_eq_D.lean`.
