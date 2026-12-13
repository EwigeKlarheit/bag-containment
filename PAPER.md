# A finite counterexample need not have a computable size bound
### Containment of single conjunctive queries under bag and set input semantics

*Private research draft · A proof guide to the accompanying Lean development*

## 1. The question and three answers

A Boolean conjunctive query is a finite list of atoms, with all variables existentially bound. Its answer is a **number**, even though there is no output column. On a finite domain, give each ground fact a natural weight. For each assignment of the variables multiply the weights of its atoms, counting occurrences; sum over assignments. Write this number as $Z_q(D)$. In bag-bag containment we ask whether $Z_q(D)\le Z_p(D)$ for every such table. Bag-set containment restricts the input weights to zero and one, without changing the sum over assignments.

An example separates the semantics. On a single point with a unary fact of weight two, mentioning that atom twice gives four instead of two. With the weight capped at one both counts are one. But in the first two theorems below, repeated atoms are unnecessary and the distinction between the input conventions can be made immaterial. In the third it is essential.

**23.** Non-containment is recursively enumerable (RE) and RE-hard under primitive recursive many-one reductions; containment is not RE. A common hard family gives the same containment answer under both input conventions. Each of the following restrictions suffices, allowing a constant bound on the pathwidth of **both** queries in each family:

* One ternary relation. Both Boolean queries are connected and constant-free, with neither repeated variables within an atom nor repeated atoms. The right query has a join tree of depth at most 554.
* One binary relation. Both queries are connected simple oriented graphs, with all arcs rising by one in a five-level assignment, no directed walk of length three, and underlying girth greater than any prescribed fixed $g$. The right graph has treewidth at most two.
* Instead compare unnormalized homomorphism counts of two connected simple undirected graphs of chromatic number four, over **all finite simple undirected targets**.

**24.** No total computable function of the query pair bounds the minimum domain size of a strict counterexample in these classes, even if arbitrary input weights are allowed. For a halting computation of $t$ instructions, the reduction forces

$$
 |D|>2^{2^{128t}}. \tag{81}
$$

Neither minimum support size nor minimum total mass admits a computable bound; in the graph variant the analogous quantities are vertex and edge counts. When comparison fails on this family, a set witness exists. In particular this does **not** imply a lower bound on the maximum weight of a single fact.

**25.** A different family, again connected simple oriented Boolean queries over one binary relation, has containment on **every set input**. Even with this promise, bag containment remains undecidable. For any total computable bound on the pair, some pair has counterexamples but every counterexample has a ground arc heavier than the proposed bound, with no restriction on domain size. This statement does not assert the width restrictions of 23.

The connection to information inequalities was studied by [Abo Khamis, Kolaitis, Ngo and Suciu](https://arxiv.org/abs/1906.09727). For a dated point of comparison, [Badia, Noguera, Petreni, Portone and Tannen, §1, v3 of 26 November 2026](https://arxiv.org/html/2610.27957v3#S1) distinguish the ordinary single-CQ bag question, described there as open, from results for unions or additional predicates. This locates the problem; it does not establish priority.

## 2. Effective syntax and finite search

Encode a query by its bound variable list, output list and atom list; variable and constant identifiers have disjoint tags. A test enumerates a natural n, a proposed output tuple and a finite association list assigning natural weights to ground atoms. Use c+n domain points, with c reserved for constant names. Enumerate every assignment, discard those missing the output and sum the remaining products. This is a primitive recursive predicate of the trial and the two codes, with weights capped at one in the set convention. Every finite interpretation of the symbols used in a query can be stored as such a list. A separate Lean bridge transports arbitrary finite domains for typed Boolean queries to and from this list semantics. Flattening the hard grammar to lists is primitive recursive, so the upper bound on the ambient codes and the lower bound on the common legal image concern the same decision test.

The upper bound concerns a total interpretation of flat codes; it does not need a recognizer for malformed inputs. Ordinary well-formed queries are represented with declared variables, consistently typed atoms and matching output arities. All reductions here produce actual constant-free Boolean codes. For simple graphs the search instead restricts its trial tables to symmetric loopless zero-one relations. Each satisfying assignment counts once, with no division by automorphisms.

## 3. Turning computation time into entropy

Start with a fixed finite register control and a variable input. The formal reduction from partial-recursive codes includes a universal program, simulation by two counters and an explicit input-loading prefix. Only the input varies in the primitive recursive writer for any one fixed control. We do not require a single compiler whose input is the description of an arbitrary control. One universal control suffices for RE-hardness. A separate fixed computation with no computable bound on its halting times supplies the witness-size conclusion. Take the larger of their two width constants.

Here is the quantitative engine. A two-counter configuration with counters $u,v$ is indexed using $2^u3^v$: multiplication and divisibility can transport the two counters and distinguish zero tests. For each destination add 127 waiting phases, shared by all transitions to it. A genuine instruction now costs 128 microsteps. The finite system assigns information variables to control states, labels, and transition data. Its score is a single integer linear combination of ordinary finite joint entropies, written as

$$
 \Delta=\sum_{l\in -}H(X_l)-\sum_{l\in +}H(X_l)
       = J_{\rm start}-10^{30} P.
$$

Here the two lists retain repetitions, $X_l$ denotes the joint observation of the listed coordinates, $J_{\rm start}$ is a conditional mutual information, and $P$ is a nonnegative sum of charges for deviations from the required copying, transport, locality and branch conditions. The charges occur **in** the inequality; they are not premises that an arbitrary database must satisfy.

A trace transports a conditional information quantity down two lanes of each transition. The local estimate doubles it up to errors paid for by $P$. The reserve $B(n)=20000\cdot10^{20}\cdot4P(3/2)^n$ pays the next error from $2B(n)-B(n+1)$; the slowdown works because $(3/2)^{128}\ge10^{20}$. Iterating along any legal prefix of $t$ undelayed instructions gives a coordinate $i$ with

$$
 H(X_i)\ge 2^{128t}\Delta + B(128t).
$$

The use of auxiliary observations in this argument is justified by the extension construction for finite samples, not an assumption on the query. A fixed sample has finitely many coordinate entropies. If execution never stops this precludes $\Delta>0$.

Conversely, on a finite halting orbit, choose a cyclic clock large enough to distinguish its positions. In the linear rank model, the starting patch has $(l+1)^2$ coordinates; the cost is bounded by a constant times $l+1$ once the orbit and clock height are fixed. Increasing the width wins against the fixed coefficient. Linear observations of a uniform binary vector then give a positive score, and every projection is uniform on its support. These are the two directions of the reduction proved in the source. No undecidability theorem for information inequalities is imported as a premise.

## 4. From entropy to a pair with twelve symbols

The obstacle is to compare products of projection sizes without giving each projection its own relation or a large arity. The following intermediate construction uses only eight binary and four ternary symbols. Powers below denote repeated conjuncts with independent private variables wherever a sum is copied. Later substitutions eliminate literal repetitions.

Use a variable for each individual coordinate, and one for each distinct positive word, negative-word suffix or empty word. Call this role set $W$ and write $k=|W|$. Use $X_i$ for a coordinate and $Z_l$ for a word node; collectively write $Z_w$ for all role variables. Let $C=1+|{-}|$, counting occurrences in the negative list. In a fixed tag slice the weight of a row $(r,Z)$ is

$$
 w=T(r)\prod_{a\in W}M(r,Z_a)
   \prod_{l\in +}\left[P_l(Z_l)\prod_{i\in l}G(Z_l,X_i)\right]
   \prod_{l\in -}\left[N_l(r,Z_l)F_l\right],
$$

where $F_{[]}=B(Z_{[]})$ and $F_{i::l}=K(r,Z_l,X_i)L(Z_l,X_i,Z_{i::l})F_l$. Define $U=(\sum w)^C$. The other count $V$ is a sum over $r$ of a product, using the abbreviations

    pick = Σz M(r,z)                  pull = Σz M(r,z) Σa G(z,a)
    push = Σxy K(r,x,y) Σz L(x,y,z)   chain_l = Σz N_l(r,z) Σa N_l(a,z).

Multiply these factors at each $r$:

    center:          [T(r) pick^k]^C
    each positive l: [Σz P_l(z)] [Σz M(r,z)P_l(z)]^(C−1) [pull^|l|]^C
    each negative l: chain_l [Σz N_l(r,z)]^(C−2) [(Σz B(z)) push^|l|]^C.

The exponent $C-2$ occurs only when $C\ge2$. All of this is positive conjunctive syntax; the subtraction in the entropy score never occurs in a query.

**Arbitrary tables.** If $U>0$, sample positive rows proportionally to $w$. Then $\log\sum w=H(r,Z)+\mathbb E\log w$. On a conditional fiber the inequality $H(Y\mid X)+\mathbb E\log a(X,Y)\le\mathbb E\log\sum_y a(X,y)$ compares each displayed factor with its row contribution. After subtracting $C$ times the expected log of the corresponding row weights, the center pays at least $CH(Z\mid r)$, each positive block at least $H(X_l)$, and each negative block at least $H(r)-H(X_l)$. In the positive block the links from a node to its coordinates cover their residual conditional entropy. In the negative block the suffix recursion accounts for uncertainty of the node given the coordinates, while the shared node in the chain counts possible row keys. Thus no functional dependencies were assumed. Summing over $r$ gives another $H(r)$. The coefficient $1+|{-}|-C$ vanishes, leaving $\log(U/V)\le\Delta$.

To force a strict score gap, let $D_t=\sum_r T(r)\,\mathrm{pick}(r)^k$ in slice $t$. In the final sum over tags $t,s,c$, use common factor $\mathrm{mark}(t,s,c)D_s$, multiplied respectively by

$$
 f(c,t)f(c,s)U_t,\qquad (\textstyle\sum_v f(c,v)^2)D_s^C V_t .
$$

On the diagonal, $U_t\le D_t^C V_t$: at most $D_t$ rows are positive and each row's $C$-th power is bounded by its root contribution. Off the diagonal the two squares dominate twice the product. Hence any strict failure yields $U_t>2V_t$, so $\Delta>\log 2$. The entropy estimate gives (81), since each coordinate takes values in the target domain.

**A halting model despite the shared symbols.** Let $R$ be the support of the binary countermodel in §3. Write $s_l$ for its projected support size and $d_l(r)$ for the number of rows agreeing with $r$ on the word. Uniformity of every projection makes $d_l(r)=|R|/s_l$. Thus

$$
 \frac{|R|^C}{\sum_{r\in R} \prod_{l\in+} s_l\prod_{l\in-}d_l(r)}
   = \exp(\Delta).
$$

Independent products preserve uniformity and raise this ratio to arbitrarily large powers. We can therefore afford any multiplicative loss depending only on the syntax. The issue is to make the loss **independent of the number of rows**.

Use full rows as keys, and cells consisting of a role and a projection onto that role's coordinates. There is a canonical choice of cells for each key. The table $M$ gives these choices, $B$ singles out the empty projection, $G$ allows a compatible subprojection, $K$ picks two cells of a key, and $L$ allows restriction of their joint data. Once the output role is fixed the compatible projection is unique. Consequently pick, pull and push are bounded respectively by $k,k^2,k^3$ on live keys.

To separate roles with few relation names, assign distinct natural tags $j$ and let $m=\sum_j j^2$. For a requested word of tag $i$, write $P_l$ using $2i$ copies of $P_0$ and one copy of $P_1$; similarly for $N_l$. These are binary symbols: the first pair uses the slice tag and the cell, the second the key and the cell. The remaining slice arguments are $T(t,r), M(r,t,z), B(t,z)$; $G,K,L$ are shared. On a cell of tag $j$, assign the two factors $A^j$ and $A^{m-j^2}$, gating the latter respectively by projected membership or agreement with a live key. Their product with the specified repetitions is

$$
 A^{2ij+m-j^2} = A^{m+i^2-(i-j)^2}.
$$

The correct role gets the peak $A^{m+i^2}$. Choose $A$ to be one plus the sum of all role projection sizes plus $k|R|$. Each wrong role loses at least a factor $A$; this absorbs their *entire sum*, not just a single bad choice. In the chain both occurrences have the same cell tag, giving the squared peak and the intended fiber degree up to a factor two. Each block contributes its peak to power $C$ on both sides. After cancellation, the loss on the right depends only on $k,C$ and the word lists. Canonical rows give the required lower bound on the left, with no need to exclude additional assignments. Take enough independent copies so the amplified ratio exceeds twice this loss. A marker selects two distinct tags, the second with $D_s=1$, and $f$ is one at just those two arguments. This realizes a strict failure.

## 5. Getting one relation and preserving width

On any target, the weight of an original atom can be defined by counting extensions into the private part of a replacement pattern. Thus a counterexample after substitution always decodes to one on the same domain. In the other direction we must realize **each weight** using a set of facts. The following patterns do so without tests for equality or distinctness in the queries.

* **Ternary.** Distinguish a value role and two ports per symbol by five-bit words. A word is a path of twenty rows in columns two and three; each four-row block identifies one designated adjacent pair of first-column labels. A tagged value guard restricts an argument to a true value in the realizing structure. With the middle argument $y$, an original triple uses rows $E(x,y,u), E(u,y,v), E(z,y,v)$ and tagged ports $u,v$; a pair needs only its first port. Each copy of a weighted fact has its own ports. The middle row forces a common owner, while equal-length paths and the bit identifications prevent a word from being read as a different word. Thus a tuple has exactly as many extensions as copies, even if two values of the tuple coincide.
* **Directed.** Replace each atom by a private center joined to each argument along a separate oriented path. Every path has the same length. Its sequence of levels starts at zero, alternates between one and two, then between two and three, and ends at four. The transition point labels the relation and argument position. Distinct centers or internal vertices are not merged in the query, even for repeated atoms. To realize a bag by a set of edges, make a center for every copy of a fact, and a fresh labeled path to each argument. Any homomorphism of a query arm respects levels because it sees both extreme levels. Distance from the bottom can increase by at most one at each step, so a complete arm must move forward on a single registered path. Hence every realization of an atom has exactly its original weight. In the other direction any graph defines atom weights by counting extensions of each private star. Sufficiently long alternating bands enforce the girth and short-directed-path conditions.

The twelve-symbol right query has a rooted join tree of depth four: branches attach at the marker, then at the key and at local fibers. Each attachment uses variables contained in an adjacent argument pair. Ternary substitution can attach at precisely those pairs, replacing each original node by a bounded tree. The checked depth bound is 554. For the binary construction use bags containing a private center and at most two adjacent arguments, then bags along its arms. The underlying right treewidth is at most two.

For pathwidth, the fixed part of the program lies in column zero. A sliding window includes that column and two neighboring columns for the varying prefix. Every word is local to some window, and word lengths are uniformly bounded for the fixed control. A role stays live in the intersection of the intervals for its letters. There are only boundedly many possible role words inside one window. Powers need only one private copy at a time; the marker and current key take a constant number of places. The substitution adds at most the largest private pattern size per bag. The primitive recursive serializers implement these same patterns with fresh names, so the width argument applies to the outputs of the actual reductions.

**Undirected comparison.** Use a nine-vertex graph with triangles 012, 123, 134, 145, 156, 567, 678 and closing edge 08. Replace every directed edge by a fresh copy, identifying ports 0 and 3 with its ordered endpoints. A triangle chain forces any homomorphism from the indicator into a union of such tiles to stay within a single tile: adjacent triangles share an edge, and every edge has a private endpoint. Every vertex of the indicator belongs to the chain. The closing edge and the finite adjacency check in Lean leave only the identity endomorphism. Thus each ordered edge in a loopless directed set yields exactly one extension, and nonedges yield none.

The corridor countermodels are loopless directed sets, so every failure is witnessed on an undirected simple target. Conversely, counting indicator extensions on any undirected simple target gives an ordinary directed bag on the same domain. The source graphs remain connected. Four colors suffice with both ports colored alike, and three colors would restrict to a three-coloring of the indicator, impossible. Lean identifies the sum of products on a symmetric zero-one table with the cardinality of the set of all graph homomorphisms. The domain lower bound applies unchanged to the vertex count; removing isolated points bounds the active domain by twice the number of ordered positive facts, so no computable bound on the number of unordered edges exists either.

## 6. From a clock to no computable bound

A proposed computable domain bound, composed with the primitive recursive pair writer, would bound the halting time whenever the computation halts, by (81). Simulate that many steps and test for a halt. This contradicts the fixed unbounded clock. The argument does not infer noncomputability from the size of a particular integer.

All variables in the hard pairs occur in atoms. Restricting to the active points preserves their counts. A table of arity at most three with $m$ positive facts uses at most $3m$ active points, and its total mass is at least $m$. This also rules out computable bounds on these two minima. In the graph case the checked estimate is $2^{2^{128t}}<4e+2$ for $e$ unordered edges. The constants are not optimized.

There is a useful consequence about compression. Fix any finite alphabet with decidable legality of descriptions and an effective decoder halting on every legal description. Even granting the decoder the input pair, the minimum description length of a counterexample has no computable bound whenever the system describes the required witnesses. Indeed, totalize the decoded size to zero on illegal strings. Take a computable upper bound over all strings within the proposed length, for example by summing over a bounded interval of their numeric codes. Apply the domain result. The separate Lean supplement proves the stronger assertion that **no winning domain size can even be named** within the proposed length on some input. Divergent programs with an undecidable halting condition are not covered.

## 7. When sets never suffice

The final reduction starts instead with a simpler varying-signature pair, before the one-relation substitution. Its basic table stores full rows and their projections in separate symbols. A marker again forces a factor-two gap. In this construction entropy is bounded by the logarithm of the total positive row weight as well as by the log domain size. The left count includes the positive weighted rows, so a winning left count itself exceeds the floor in (81). We must force this large count into a literal fact, not a simulated one.

Prefix every old atom by two columns. Let u(i,j),v(i,j) be q,p evaluated on that slice. Add binary L and unary E, and put C(t,b) = L(t,b) E(b) v(b,b) u(t,t). The following sums are the semantics of ordinary positive conjunctions, with all internal variables in different copies fresh:

    Q = sum_{t,b} C(t,b) E(t) u(t,b)
    P = sum_{t,b,z} C(t,b) E(z) v(z,b) u(t,z)^2.

If Q>P, a winning outer pair has C>0. Keeping only z=t shows u(t,b)>v(t,b). Keeping only z=b shows E(t)>u(t,b), since both E(b) and v(b,b) are positive. These are separate inequalities, so there is no assumption that the two tags are distinct. Consequently sets cannot witness failure. Conversely take a winning marked slice with counts u>v, and choose different tags t,b. All other slices contain only the all-b tuple of weight one for each symbol, giving value one by safety. Let L be the singleton (t,b), E(b)=1, E(t)=u^2+1 and E zero elsewhere. Then Q−P = E(t)(u−v)−u^2 > 0. The bound on the marked count therefore passes to one actual fact of the outer input, not merely to a simulated weight.

Counting star extensions would allow large simulated multiplicities even for a simple graph. To avoid that, expand only the atoms other than E after adding their common hub c. Replace every E(x) by the single arc x → j with common j, and add c → j once. Fixing c,j gives a nonnegative scalar times the selector, with E(x) exactly the weight of a ground arc. A positive difference forces a positive slice and a genuinely heavy edge.

For the converse realize the non-E database using a single live hub c=t. Add a terminal vertex j in level one, and arcs t → j and b → j of the required weights. A complete arm cannot use that terminal since each internal level-one point also sees level two. The ordinary paths supply no common outgoing neighbor of distinct bottom vertices. A positive right-hand term needs L(t,b), E(b), and c → j; the only possible choice for j is therefore the added terminal. This proves exact reflection of failure without reversing the heavy-edge requirement. The construction uses connected simple oriented queries. No treewidth bound is imposed in this multiplicity claim.

The two promises should not be interchanged. For 23–24, a negative containment answer always has a set witness on the hard image. For 25, there is no set witness on any constructed instance. It is the second family that refutes a computable bound on the largest necessary multiplicity.

## Verification and contribution note

[The statement map](FORMALIZATION.md) identifies the quantified Lean statements and proof paths for each claim. The construction above differs from intermediate steps of the supplied notes, notably in the fixed-vocabulary encoding, shared delays and exposed-edge reduction. The checked objects are the stated conclusions, not every argument in those notes. See [the replay guide](README.md) for the pinned environment.

AI-assisted research, mathematical derivation, Lean implementation and drafting contributed to this artifact. The allocation of work between human and model contributors, authorship, and any eventual release terms remain to be confirmed. This private draft makes no priority claim.
