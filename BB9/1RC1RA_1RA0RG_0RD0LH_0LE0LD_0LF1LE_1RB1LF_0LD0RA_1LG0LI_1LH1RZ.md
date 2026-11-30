# BB(9): `1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH1RZ` (Q9)

A 9-state, 2-symbol Turing machine that halts from the blank tape with

    f_(ω+1)(3↑↑↑3) < σ   and   graham(3↑↑↑3) < σ,

where graham(n) is Graham's sequence (graham(64) is Graham's number). Below it is called **Q9**. It was found by
Teruhashisama and Gemini (November 2026; bbchallenge wiki, claimed, section 7). Here the halting and the bounds are
proved in Coq with no axioms ([`verify_q9/`](verify_q9/)). Q9 is an f_(ω+1)-level machine, so it is far above h003,
the previous BB(9) entry (f_ω⁷(12) < σ), but this is a comparison of growth classes, not a Coq theorem: h003 has no
proved upper bound.

## 1. Main facts

| | |
|---|---|
| machine | Q9 = `1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH1RZ` (I1 = `1RZ`, the halt; in the Coq files I1 is `---`, undefined; the finders write the string with `1LH---`) |
| halting | I reads a 1, so σ = N, the number of ones on the halted tape (writing `1RZ` there changes nothing) |
| proved bounds (Coq) | f_(ω+1)(f_4(f_3(f_2(8)))) < σ; f_(ω+1)(3↑↑↑3) < σ; graham(64) < σ; graham(3↑↑↑3) < σ |
| theorems | `q9_table`, `q9_halts`, `q9_halting_config`, `q9_score`, `q9_score_arrow`, `q9_score_graham64`, `q9_score_graham333`, in [`verify_q9/q9/Q9Statement.v`](verify_q9/q9/Q9Statement.v) |
| exact score | not computed; no upper bound is proved |
| steps | not computed |
| checked | CI job `bb9-q9` |

The table:

| | 0 | 1 | |
|---|---|---|---|
| A | 1RC | 1RA | |
| B | 1RA | 0RG | |
| C | 0RD | 0LH | champ_231: C1 is the halt |
| D | 0LE | 0LD | |
| E | 0LF | 1LE | |
| F | 1RB | 1LF | |
| G | 0LD | 0RA | |
| H | 1LG | 0LI | new |
| I | 1LH | 1RZ | new; I1 is the halt |

**Relation to champ_231.** States A–G are the BB(7) entry before K1, champ_231 =
`1RB0RG_1RC1RB_0RD---_0LE0LD_0LF1LE_1RA1LF_0LD0RB`
([`../BB7/1RB0RG_..._0LD0RB.md`](../BB7/1RB0RG_1RC1RB_0RD---_0LE0LD_0LF1LE_1RA1LF_0LD0RB.md)), with its states A and B
exchanged (so Q9 starts in the state that is champ_231's B), and with champ_231's halting transition C1 redirected to
`0LH`, into two new states H and I. H and I only move left; they return to G (H0 = `1LG`) or to H (I0 = `1LH`), or
halt (I1). champ_231 is a counter with a fixed number of digit levels (about 20). In Q9 every local rule except R0
(section 2) passes through H and I, that is, through the moments where champ_231 would halt; these rules rebuild the
front of the block list, rule T rebuilds the whole tape at the end of each epoch, and the number of levels of the next
counter is a number produced by the previous one (section 3).

## 2. Configurations and local rules

All the work happens at moments of the form

    0^∞ 1 1 1 A> 0 0 1^x 00 1^b1 00 1^b2 ... 00 1^bn 0^∞

(state A on the first 0 right of three 1s), written as the block list [x, b1, ..., bn]. Blocks are separated by
exactly two 0s, and a block may be empty (0^4 between two blocks is one empty block). In Coq this is `blk` in
[`verify_q9/q9/Q9Defs.v`](verify_q9/q9/Q9Defs.v); the first such moments of the run are [] at step 14, [2, 1] at
step 76 and [8, 0, 2, 2, 2, 1] at step 539. Write 0^i and 2^i for i blocks 0 and i blocks 2. The local rules (each
one a Coq theorem about the machine, `Q9Rules.v`; R and the tail after the blocks shown are arbitrary):

| rule | before | after | condition |
|---|---|---|---|
| R0 | [x, 0^i, d+2, R] | [2^i, 3x+6−2i, d, R] (i = 0: [3x+6, d, R]) | i ≤ x |
| R1 | [x, 1, 0, d+2, R] | [8, 3x+4, d, R] | |
| R2 | [x, 0, 1, 0, d+2, R] | [2, 14, 3x+2, d, R] | x ≥ 1 |
| K2 | [x, 0, 0, 1, 0, d+2, R] | [13, 1, 0, 3x+2, d, R] | x ≥ 1 |
| R3 | [x, 0^k, 1, 0, d+2, R] | [13, 0, 2^(k−3), 3, 0, 3x+6−2k, d, R] | 3 ≤ k ≤ x |
| X1 | [x, 1, d+4, R] | [9x+26, d, R] | |
| T | [2y, 0^k, 1] (blank after) | [13, 0, 2^(k−3), 3, 0, 2^(3y+1−k), 1] | 3 ≤ k ≤ 3y |
| H | [x, 1, 1, 0, d+2, R] | halt, with 3x + 11 + d + ΣR ones | |
| start | blank tape | [8, 0, 2, 2, 2, 1] | |

Every rule except H leads to another block moment; H is the only way the machine halts.

**Consumption.** R0 is the engine. With i = 0 it takes two units from block 1 and maps x to 3x + 6, so a block
2t in front of nothing else is consumed into x ↦ 3^t·(x + 3) − 3. With i ≥ 1 empty blocks in front, it refills them
with 2s and puts 3x + 6 − 2i into the block behind them, and those 2s are consumed in turn, one level down. This gives
the functions Gq k (`Q9AbsMath.v`, sealed so that Coq never unfolds their values):

    Gq 0 X = 3X + 6,   Gq (k+1) X = (Gq k)^((3X + 6 − 2(k+1))/2)(Hq k),   Hq 0 = 2,   Hq (k+1) = Gq k (Hq k),

with [X, 0^k, d+2, R] →⁺ [Gq k X, 0^k, d, R] for even X ≥ k (`Gok`), and the general consumption of a list of even
blocks with no two adjacent empty blocks (`Clear`). Gq k X ≥ f_(k+1)(X) for X ≥ 2k (`G_f1`), so a block behind k
empty blocks is consumed at level k+1 of the fast-growing hierarchy. The last step of every consumption is an R0 with
i = 1 followed by a chain of R0 with i = 0, so every block made this way has the form Y = 5·3^N − 3 (`G_form`).

## 3. Epochs and the 3-adic descent

### 3.1 One epoch

A *terminal* moment is [Y, 0^K, 1] with the tape blank after the final 1. Rule T turns [2y, 0^K, 1] into

    S(K−3, 2^m),   m = 3y + 1 − K,   where S(j, T) = [13, 0, 2^j, 3, 0, T, 1]

(T is a list of even blocks; `S_l` in `Q9AbsEpoch.v`). For j ≥ 3 one *S-round* takes S(j, T) to S(j−3, T'), where T'
has one block more than T (`S_round`). For T = [t+2, R']: R0 and 21 more R0 steps turn [13, 0, 2, ...] into
[x1, 1, 0, ...] with x1 = (Gq 0)^21(2); R1 gives [8, 3x1+4, 0, 2^(j−2), 3, 0, T, 1]; consumption clears the j blocks
after the 8 into one block Z, followed by 0^j; the consumption of the block 3 behind these j empty blocks (Gq j) leaves
[Gq j Z, 0^j, 1, 0, T, 1]; and R3 with k = j rebuilds the front:

    S(j, [t+2, R'])  →*  S(j−3, [W, t, R']),   W = 3·Gq j Z + 6 − 2j.

So after (K−3−j0)/3 rounds the epoch reaches S(j0, T) with j0 = (K − 3) mod 3 and |T| = m + (K−3−j0)/3, and all
blocks of T are even. Then (`End0`, `End1`, `End2`):

- j0 = 0 (K ≡ 0 mod 3): [13, 0, 3, 0, T, 1] → [x1, 1, 1, 0, T, 1], and rule H halts the machine.
- j0 = 1 (K ≡ 1 mod 3): R1, a consumption and R2, then a consumption of all of T, end at a new terminal
  [Y', 0^(|T|+2), 1] with Y' ≥ f_ω(|T|).
- j0 = 2 (K ≡ 2 mod 3): R1, a consumption, K2, R1, R0 steps and X1, then a consumption of all of T, end at a new
  terminal [Y', 0^(|T|+1), 1] with Y' ≥ f_ω(|T| − 1).

The final consumption of T is the f_ω step: while T is cleared from the front, the blocks behind it are consumed
behind more and more empty blocks, up to |T| of them, that is at levels up to about |T| of the fast-growing
hierarchy. Writing K = 3q + r, the next terminal has (`Epoch_1`, `Epoch_2`)

    K = 3q + 4  ↦  K' = 3y − 2q − 1,        K = 3q + 5  ↦  K' = 3y − 2q − 3,

and Y' + 3 = 5·3^N' again, with Y' ≥ f_ω(K' − 2).

### 3.2 The descent

Every terminal block is Y = 2y = 5·3^N − 3, and N grows from epoch to epoch. Put u = 2K + 5. For K = 3q + 5,
u = 6q + 15 and

    u' = 2K' + 5 = 6y − 4q − 1 = 5·3^(N+1) − (2/3)·u.

So if u = 3^(a+1)·(3s + 2) and N ≥ a + 1, then u' = 3^a·(3s' + 2) with s' = 5·3^(N−a) − 2s − 2: each epoch removes
exactly one factor 3 from u and keeps the cofactor ≡ 2 (mod 3). While a ≥ 1, u ≡ 0 (mod 3), so K ≡ 2 (mod 3) and the
epoch ends in a new terminal; when a = 0, u ≡ 2 (mod 3), so K ≡ 0 (mod 3) and the epoch halts. This is `Descent` in
`Q9Abstract.v`, by induction on a, with σ > f_ω^a(2y).

### 3.3 The run

From [8, 0, 2, 2, 2, 1] (step 539) a consumption gives the first terminal [Y1, 0^4, 1] with
Y1 = Gq 3 (Gq 2 (Gq 1 8)) = 5·3^(N1) − 3. Its size is

    N1 ≥ f_4(f_3(f_2(8))) ≥ 3↑↑↑3                         (start_terminal2, arrow333_le_M).

K1 = 4 ≡ 1, so epoch 1 ends in a terminal with K2 = 3y1 − 1 ≡ 2; epoch 2 ends with K3 ≡ 1; epoch 3 ends with K4, and
working out u4 = 2K4 + 5 from y1 (2y1 = 5·3^(N1) − 3) gives u4 = 3^(N1−1)·(3s + 2) (`first_epochs`). The descent then
runs N1 − 1 more epochs with K ≡ 2, and the epoch after terminal N1 + 3 halts. Each of the N1 + 2 epochs that end in a
terminal applies f_ω at least once, so

    σ > f_ω^(N1+2)(Y1) ≥ f_ω^(N1)(N1) = f_(ω+1)(N1) ≥ f_(ω+1)(f_4(f_3(f_2(8)))) ≥ f_(ω+1)(3↑↑↑3).

For Graham's sequence, 3↑^g 3 ≤ f_ω(f_ω(g)) for g ≥ 2 (`graham_step`), so graham(n) ≤ f_ω^(2n)(4) ≤ f_(ω+1)(2n + 4)
(`graham_le`), and both graham(64) and graham(3↑↑↑3) are at most f_(ω+1)(f_4(f_3(f_2(8)))).

## 4. Comparison with other entries

- **h003** (the previous BB(9) entry, f_ω⁷(12) < σ): Q9's proved bound is f_(ω+1)-level, so far above h003's. There
  is no Coq comparison of the two scores, because h003 has no proved upper bound.
- **n1** (the BB(10) entry, f_(ω+1)((3T − 13)/7 − 2) < N, T = 2↑^37 3): its proved bound is above Q9's (same level,
  much larger argument), so the BB(10) row is unchanged.

## 5. The Coq proof

[`verify_q9/`](verify_q9/) (busycoq `bd2e36f`, Coq 8.20.1). To check the claims, read
[`verify_q9/q9/Q9Statement.v`](verify_q9/q9/Q9Statement.v) with the definitions it uses: `tm` in
[`Q9Defs.v`](verify_q9/q9/Q9Defs.v), `ones` (with `count1`, `sym_val`) in [`Q9AbsEpoch.v`](verify_q9/q9/Q9AbsEpoch.v),
`iter`, `f`, `f_omega`, `f_omega1` in [`Q9AbsMath.v`](verify_q9/q9/Q9AbsMath.v), `arrow` and `graham` in
[`Q9Bound2.v`](verify_q9/q9/Q9Bound2.v), and busycoq's `TM.v`. It proves:

- `q9_table : String.length q9_string = 62 /\ forall q s, tm (q, s) = parse_slot q9_string (st_idx q) (sym_idx s)`
  (the parser of `BB7/kropitz/KStatement.v`, for nine states);
- `q9_halts : halts tm c0`;
- `q9_halting_config : exists c N, c0 -->* c /\ halted tm c /\ ones c N /\ graham (arrow 3 3 3) < N`;
- `q9_score : forall c N, c0 -->* c -> halted tm c -> ones c N -> f_omega1 (f 4 (f 3 (f 2 8))) < N`;
- `q9_score_arrow`, `q9_score_graham64`, `q9_score_graham333`: the same with `f_omega1 (arrow 3 3 3) < N`,
  `graham 64 < N` and `graham (arrow 3 3 3) < N`.

Here `f 0 = S`, `f (k+1) n = (f k)^n(n)`, `f_omega n = f n n`, `f_omega1 n = f_omega^n(n)` (the standard
fast-growing hierarchy, the same text as `BB8/verify_m8/Defs.v`, where `f_omega1` is called `f_w1`),
`arrow 0 a b = a·b`, `arrow (n+1) a b = (arrow n a)^b(1)` (so `arrow n a b` = a↑^n b), `graham 0 = 4` and
`graham (n+1) = arrow (graham n) 3 3`. `probe.v` prints these definitions and runs `Print Assumptions` on the seven
theorems: "Closed under the global context" for all.

The layers:

- `Q9Defs.v`: the machine, the block encoding `blk`, the halting configuration of rule H, and the statements of the
  nine local rules as propositions (`all_rules`). The other files prove these propositions or use them.
- `Q9Start.v` (the first 539 steps, executed), `Q9Lem.v` (crossings of runs of 1s, the tripling loop behind R0, and
  the pieces shared by the rules), `Q9Rules.v`: `all_rules_ok : all_rules`, on the machine itself.
- `Q9AbsMath.v`, `Q9AbsClear.v`, `Q9AbsEpoch.v`, `Q9Abstract.v`, `Q9Bound2.v`: halting and the bounds from
  `all_rules` alone (taken as a hypothesis): the functions Gq/Hq and their growth, consumption, S-rounds and epochs,
  the descent, the first three epochs, the start, and the arrow and Graham bounds.
- `Q9Statement.v`: the table check, uniqueness of the halting configuration and of its count of ones (busycoq
  machines are deterministic), and the statements.

## 6. Verification

- Coq: [`verify_q9/`](verify_q9/), CI job `bb9-q9` (`python3 check.py -j 4`: compiles 12 files, runs the probe,
  requires seven closed theorems and no Admitted/Axiom/admit/Parameter). A local clean build took 193 s at two
  files in parallel; in CI the job takes about 2.5 minutes (62 s for the build).
- Before the proof, each local rule was checked by literal simulation on grids of parameters, and the epoch
  recurrence was iterated on run-length lists with the big values kept symbolic.
- The finders' Lean proof (section 7) was not built or checked here.
- Not yet reviewed by the bbchallenge community.

## 7. Credit

- **Machine**: found by Teruhashisama and Gemini (November 2026). The bbchallenge wiki's Champions page (2-symbol
  table, BB(9) row, read 2026-11-29) lists it with ">fω+1(3↑↑↑3)>g64", credited to "Teruhashisama and Gemini in Nov
  2026 (claimed)", with the verification note "Claimed analysis by Gemini never verified." The repository
  [Teruhashisama/bb9-gt-g64-lean](https://github.com/Teruhashisama/bb9-gt-g64-lean) (created 2026-11-28, MIT; the
  wiki's link has a typo) names the machine P6_G64 and gives a Lean 4.16.0 proof without Mathlib, co-created with
  "Gemini-neon", whose headline is σ ≥ graham(3↑↑↑3) + 1 and more than graham(3↑↑↑3) steps. That proof was not built
  or checked here. The bound on σ is the same as `q9_score_graham333`; the step count is not proved here.
- **Analysis, Coq proof and this write-up**: this project (the repository owner with Claude models as agents),
  2026-11-29. The analysis and the proof were done independently, before we read the finders' repository; its
  README describes the same descent (q = 2k + 5).
