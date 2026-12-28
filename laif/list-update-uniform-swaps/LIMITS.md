# How far proofs with pair weights can go

*28 December 2026*

Model and notation are those of [`README.md`](README.md): swap cost 1, a request at position l costs l-1, and OPT2 is the sum of the pair optima. The proofs of Theorems 1 and 2 there use weights that depend only on the requested item and its own earlier actions, and a potential that is a sum over pairs. Here it is shown that for a class of rules that contains both rules of that page such a proof cannot give a ratio below 3 + 1/91.

## The class

Every item sits at a *place*. The places of an item x are its place in the starting list and, for each request to x, the front of the list at the time of this request. On a request to x, x stays where it is, or it goes to one of its places in front of it (a place made at an earlier request to x and newer than the one at which x sits, or the front of the list at this moment). So the list is sorted by the times at which the places of the items were made, the newest first, and the items that are still at their places of the starting list are at the end, in the starting order.

An *action* of x at a request consists of the choice of its new place (stay, or one of the places above, named by the request at which it was made) and of the change of its own memory (marks, bits, counters). The *private state* σ of x is the sequence of all its actions so far, one for each request to x. So the memory of x is a function of σ. It does not record anything else about the list, such as the positions or the requests of other items. For each σ the set A(σ) of possible actions is finite and depends only on σ. Random choices enter only through the weights of the actions.

The *state of a pair* {x,y} consists of the order of x and y and of all their places, the preference of the pair (one of the two items, or tied) and both private states. A request to a third item does not change it. The new state after a request to x, the *pair cost* (1 if y is in front of x, 1 more if x passes y) and the growth inc of the pair optimum (1 if y was preferred before, else 0) depend only on the old state and on the action of x.

A *pair certificate* with constant R for private weights p_a(σ) is a function Φ of the pair state that is bounded below and satisfies, in every pair state that can be reached from the start by actions of positive weight, for a request to either item,

&emsp;E[pair cost + Φ(new state)] ≤ Φ(old state) + R·inc,   (1)

where the action is drawn with the weights p_a(σ) of the requested item. As in [`README.md`](README.md), (1) gives a deterministic rule with cost at most R·OPT2 + c, where c depends only on the starting list and Φ.

**Theorem A.** If a rule of the class has a pair certificate with constant R, then R ≥ 3 + 1/91.

**Theorem B.** Looking at the whole list does not help as long as the potential is a sum over pairs. Let Φ be a function of the pair state that is bounded below, and suppose that for every private state σ of x and every finite family of pair states {x,y_1}, ..., {x,y_r} in which x has this private state, some action a in A(σ) satisfies

&emsp;Σ_i v_a(s_i) ≤ 0, where v_a(s) = pair cost + Φ(new state) - Φ(s) - R·inc,   (2)

s_i being the state of {x,y_i}. All pair states that arise under arbitrary choices of actions are admitted here. Then there are private weights p_a(σ) for which Φ is a pair certificate with constant R, and so R ≥ 3 + 1/91.

A proof of a smaller ratio therefore needs something outside this setting: other actions, a memory that depends on more than the item's own actions, a potential that is not a sum of functions of the pair states, a comparison with OPT that does not go through OPT2, or an argument that uses which families of pair states occur together in a list.

## Proof of Theorem B

Fix σ, and let V be the set of the vectors (v_a(s))_a in R^A, A = A(σ), over all pair states s in which x has the private state σ. By (2), taken with repetitions, no sum of finitely many vectors of V has only positive coordinates. So no convex combination with rational coefficients lies in the open positive orthant, and since the orthant is open, no convex combination at all does. The convex hull of V and the open positive orthant are disjoint convex sets. Hence there is a vector p ≠ 0 with p·v ≤ 0 for v in V and p·w ≥ 0 for w in the orthant, so all p_a ≥ 0. Divide by the sum of the p_a. This is (1) for a request to x. ∎

## Proof of Theorem A

Since inc ≥ 0, a certificate with constant R is also one for every larger constant. So let R = 3 + e with e ≥ 0; we show e ≥ 1/91.

A pair state is of type α, β or γ if the item in front is preferred, the pair is tied, or the item behind is preferred. The start state has type α. Let μ be the infimum of Φ over all reachable states of type α. It is finite, since the start state has type α and Φ is bounded below.

**Step 0 (free requests).** In a state of type α a request to the front item costs 0, inc = 0, the order and the type stay, and the mean of Φ does not grow.

**Step 1.** Φ ≥ μ + 2 on all reachable states of type β and γ. *Proof.* Request the item behind until it passes. This costs 1 for each request and 1 for the pass, and inc = 0 each time. By (1) the mean cost is at most Φ minus the infimum of Φ, so the pass happens after finitely many requests with probability 1, and the cost is at least 2. The state after the pass has type α.

**Step 2 (blocks).** Let h ≥ 0 and let s be a reachable state of type α with Φ(s) ≤ μ + h. Request the item behind until it passes, and let T be the number of requests. The first request has inc = 1, the others 0, and the cost is T + 1. If T = 1, the end state has type β; if T ≥ 2, it has type α. By (1) and Step 1

&emsp;μ + h + 3 + e ≥ E[T + 1 + Φ(end)] ≥ μ + 4·P(T = 1) + E[T + 1 + Φ(end) - μ; T ≥ 2],

and T + 1 ≥ 4 for T ≥ 3. Hence

&emsp;P(T ≠ 2) + E[Φ(end) - μ; T = 2] ≤ e + h.   (3)

A *block* consists of two requests to the item that is behind; it succeeds if this item passes at the second request and not at the first. A *free request* is a request to the item in front in a state of type α. Take a fixed word that starts in a state s of type α with Φ(s) ≤ μ + h and consists of N blocks, with any numbers of free requests before, between and after them. Which item is in front, and so which requests are free and which form a block, is determined under the assumption that all earlier blocks have succeeded. The word does not change if a block fails. By Step 0 and (3), applied to one block after the other on the event that the earlier ones have succeeded,

&emsp;P(not all N blocks succeed) ≤ N·e + h.   (4)

**Notation.** Fix h > 0 and a reachable state s_1 of type α with Φ(s_1) ≤ μ + h. Let f be its front item and b the item behind. All words below start in s_1. Count the requests to f, and those to b, from s_1 on by 1, 2, ...; the finitely many older places of the two items get the numbers 0, -1, -2, .... Let J_k(f) be the number of the request at which the place was made at which f sits after its k-th request. So J_k(f) ≤ k, with equality if f went to the front, and J_k(f) does not decrease in k, since items move only forward. The same for b. The weights are private. So the law of the sequence J_1(f), J_2(f), ... is the same for all words, and likewise for b.

**Step 3 (the places get newer).**

- Word f^M b b f f with M ≥ 0, two blocks. If both succeed, f passes b at its request M+2 and not at its request M+1, and b does not move in between. So P(J_k(f) > J_{k-1}(f)) ≥ 1 - 2e - h for k ≥ 2.
- Word b b b^r f f b b with r ≥ 0, three blocks. In the same way P(J_k(b) > J_{k-1}(b)) ≥ 1 - 3e - h for k ≥ 4.

The mean number of indices k ≤ K at which J_k does not grow is at most (2e + h)K + 1 for f and (3e + h)K + 3 for b. If J_K ≤ 0, this number is at least K - c with a constant c that depends only on s_1. By Markov's inequality

&emsp;limsup P(J_K(f) ≤ 0) ≤ 2e + h and limsup P(J_K(b) ≤ 0) ≤ 3e + h as K → ∞.   (5)

**Step 4 (each item goes to the place of its previous request).**

- P(J_k(f) = k-1) ≥ 1 - 7e - 3h for k ≥ 2. *Proof.* Let k = M+2. In the word f^M b b b^m f f with large m both blocks succeed except with probability 2e + h. By (5), except with probability 3e + h + o(1), b sits before the last two requests at a place made after s_1, hence after the M-th request to f. Since f passes b at its request M+2, J_k(f) is M+1 or M+2. In the word f^{M+1} b b f f the request M+2 to f is the first one of the second block. If J_k(f) = M+2, f goes to the front at this request, and one of the two blocks fails. So P(J_k(f) = M+2) ≤ 2e + h. The law of J_k(f) does not depend on m, so the o(1) disappears.
- P(J_k(b) = k-1) ≥ 1 - 8e - 3h for k ≥ 4. *Proof.* Let k = r+4. The word b b b^r f f f^m b b has three blocks, and f sits at a place made after s_1 except with probability 2e + h + o(1); so J_k(b) is r+3 or r+4 except with probability 5e + 2h + o(1). By the word b b b^{r+1} f f b b, P(J_k(b) = r+4) ≤ 3e + h.
- P(J_1(f) = 1) ≤ 2e + h, by the word b b f f.

**Step 5 (alternating requests).** Take the word b^4 (f b)^N. The preferences, and so inc, are fixed by the word: inc is 1 at the first b, 0 at the next three, and 1 at each f and 0 at each b after that. The sum is N + 1. At the end b is preferred, so Φ(end) ≥ μ by Step 1.

The mean cost of b^4 is at least 3 - (e + h) by (3), and that of the first f at least 1 - (e + h), since f is behind b if the first block succeeds. Now let 2 ≤ j ≤ N.

- The j-th f. Suppose J_{j-1}(f) = j-2 (for j = 2: J_1(f) ≤ 0), J_{3+j}(b) = 2+j and J_j(f) = j-1. The request 2+j to b comes directly before the request j-1 to f, and after the request j-2 to f. So f is behind b before the request and in front of b after it, and the cost is 2. The assumption fails with probability at most 22e + 9h.
- The next b, which is the request 4+j to b. Suppose J_{3+j}(b) = 2+j, J_j(f) = j-1 and J_{4+j}(b) = 3+j. The request 3+j to b comes directly after the request j-1 to f. So b passes f, and the cost is 2. The assumption fails with probability at most 23e + 9h.

Hence the mean cost of the word is at least 4 - 2e - 2h + (N-1)(4 - 90e - 36h). By (1) it is at most (3 + e)(N + 1) + Φ(s_1) - μ ≤ (3 + e)(N + 1) + h. Divide by N and let N → ∞ with h fixed: 4 - 90e - 36h ≤ 3 + e. With h → 0 this gives 91e ≥ 1. ∎

## Scope

The constant 1/91 is not claimed to be optimal. The theorems concern the method, not the best ratio of deterministic algorithms, for which 3 remains the lower bound cited in [`README.md`](README.md). The proofs are not formalized. To our knowledge the results are new.
