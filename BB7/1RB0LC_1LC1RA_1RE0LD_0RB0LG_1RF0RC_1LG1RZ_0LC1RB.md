# BB(7): `1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LG1RZ_0LC1RB` (Kropitz's K1)

A 7-state, 2-symbol Turing machine that halts from the blank tape with

    σ = 28 + 8·Xh + 2·A2  >  f_ω(f_ω(2↑↑↑4)),

where Xh and A2 are the explicit numbers of section 3. It was found by Pavel Kropitz (November 2026, bbchallenge wiki,
BB(7) page), where it is listed as the first 7-state iterated-Ackermann-level machine with σ > f_ω²(2↑↑↑4), without a
proof. Here the halting, the exact score and that bound are proved in Coq with no axioms ([`kropitz/`](kropitz/)),
for K1 and for its two tied siblings. The score is far above champ_231's exact score 2·W 20 5 + 7 (the previous entry,
[`1RB0RG_1RC1RB_0RD---_0LE0LD_0LF1LE_1RA1LF_0LD0RB.md`](1RB0RG_1RC1RB_0RD---_0LE0LD_0LF1LE_1RA1LF_0LD0RB.md)), and
that is a Coq theorem too.

## 1. Main facts

| | |
|---|---|
| machine | K1 = `1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LG1RZ_0LC1RB` (F1 = `1RZ`; in the Coq files F1 is `---`, undefined) |
| siblings | K2 = `1RB0LC_1LC1RA_1RE0LD_0RB0LG_0RF0RC_1LA1RZ_0LC1RB` (E0 = `0RF`, F0 = `1LA`), K3 = `1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1RA1RZ_0LC1RB` (F0 = `1RA`) |
| halting | F reads a 1, so σ = N, the number of ones on the halted tape (writing `1RZ` there changes nothing) |
| exact score | σ(K1) = σ(K3) = 28 + 8·Xh + 2·A2; σ(K2) = 27 + 8·Xh + 2·A2 = σ(K1) − 1 |
| proved bounds (Coq) | f_ω(f_ω(2↑↑↑4)) < σ; 2·W 20 5 + 7 < σ (champ_231's exact score); W0 + 4 = 2↑↑↑4 |
| theorems | `k1_table`, `k1_halts`, `k1_halting_config`, `k1_score`, `k1_fgh`, `k1_beats_champ231` (and `k2_*`, `k3_*`), in [`kropitz/KStatement.v`](kropitz/KStatement.v), [`KStatement2.v`](kropitz/KStatement2.v), [`KStatement3.v`](kropitz/KStatement3.v) |
| checked | CI job `bb7-kropitz`; independent simulator [`tools/k1_list_chk.py`](tools/k1_list_chk.py) |

**The three machines are not quite tied.** The wiki lists K1, K2 and K3 as tied. K3 has the same configurations as
K1 (it reaches them in fewer steps) and the same score. K2 runs through the same configurations step for step,
except that the cell just left of the head is 0 where K1 has a 1; at the halt that cell is part of the tape, so K2
ends with one 1 fewer: σ(K2) = σ(K1) − 1 (theorem `k2_score`).

## 2. Configurations and rules

The table:

| | 0 | 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1LC | 1RA |
| C | 1RE | 0LD |
| D | 0RB | 0LG |
| E | 1RF | 0RC |
| F | 1LG | 1RZ |
| G | 0LC | 1RB |

Write the tape in run form: runs of ones separated by single zeros, and 1^a for a single ones separated by single
zeros (an *item* of a units). At the moments where the head steps onto the blank cell right of the word in state F,
the word is

    2 (5+4h) 1^a1 (5+4 j1) 1^a2 ... (5+4 j_(m-1)) 1^am 3 2

a sentinel `2 (5+4h)`, then items separated by runs 5+4j (*separators of weight j*), then the marker `3 2`. The last
item may be "−1": then its end `(5+4j) 1^-1 3` is the single run 4j+7. All the work happens at the right end, on the
last two items [.., y, j, N]. With D(N) = 2N + 9 (D(−1) = 7), T_0 = () and T_(j+1) = (separator of weight j, item −1):

| rule | before | after |
|---|---|---|
| PQ (y ≥ 5) | [.., y, j, N] | [.., y−4, 0, D(N), T_j] |
| carry (y = 3) | [.., x, i, 3, j, N] | [.., x, i+1, D(N), T_j] (x, i may be the sentinel's "2", h) |
| halt (y = 1) | [.., x, i, 1, j+1, N] | halts, with 36 + 4n + 2i + 2j ones when the list is [(1, i), (n+1, j+1)] |
| rebuild | 2 (5+4h) 1^A 3 2 | 2 5 1^(9+2h) (4A+7) 2, i.e. [A] with sentinel h becomes [9+2h, −1] with weight A, h := 0 |

Inside PQ the item y loses one unit to the marker, the last item's units are counted into a run of 4N+14 ones (the
"level-1 doubling" N → 2N+9), and the weight j of the separator is carried through as 2j single units and rebuilt into
T_j. Every item that the run creates is 3 (mod 4) (D(N) for N odd, and −1), so the run halts only when an item 1 (mod
4) runs out: a top item 9+2h made by a rebuild with h even.

## 3. The high-level rule and the score

Encode the last item as w: −1 ↦ w = 0, 2w − 1 ↦ w. Let g0(w) = 2w + 4 and

    G 0 w = g0^(w+2)(0),   G (K+1) w = (G K)^(w+2)(0).

Separator weights are preserved by the process, which gives two lemmas proved together by induction on K (inner
induction on the item):

- **STEP K**: an item y+4 whose right separator has weight K becomes y, and w becomes g0(w) (K = 0) or G (K−1) w (K ≥ 1);
- **CHAIN K**: a fresh pair (item 4w+7, weight K, item −1) collapses to the value G K w and adds K+1 to the weight of
  the separator on its left.

So a top item 3 + 4m with weight A+1 under the sentinel runs to a rebuild, and the next top item is 13 + 2A. The run:

1. Step 1616 (K3: step 1508): `2 5 1^7 15 2`, the list [7, −1] with weight 2.
2. Round 0 (top item 7): rebuild with top item 15 and weight 2·W0 − 1, where W0 = G 1 (G 1 0) = 2↑↑↑4 − 4.
3. Round 1 (top item 15): rebuild with top item 4·W0 + 9 and weight 2·W1 − 1, W1 = G A1 ((G A1)^3 0), A1 = 2(W0 − 1).
4. Round 2: 4·W0 + 9 ≡ 1 (mod 4), so the top item runs out at 1 and the machine halts, after W0 + 2 steps of weight
   2·W1 − 1, with last value Xh = (G A2)^(W0+2)(0), A2 = 2(W1 − 1).

The halting tape is [(1, 0), (2·Xh − 1, 2·W1 − 1)] under the halt rule, so

    σ = 36 + 4·2(Xh − 1) + 2·A2 = 28 + 8·Xh + 2·A2.

For the bounds: G 0 w + 4 = 2^(w+4), so G 1 0 = 2↑↑4 − 4 = 65532 and W0 + 4 = 2↑↑↑4 (`W0_arrow`). In the
fast-growing hierarchy, f_(K+1)(w) ≤ G K ((K+1)·w) (`fgh_G`), which gives f_ω(W0 + 4) ≤ W1 and
f_ω(f_ω(W0 + 4)) ≤ Xh (`fgh4_le_Xh`). G is far above champ_231's recursion: U j x ≤ G (2j) x and W j B ≤ (G (2j))^j(B)
for j ≤ 100 (`UW_le`), so W 20 5 ≤ G 41 19 and 2·W 20 5 + 7 < Xh (`champ231_lt_Xh`).

## 4. Relation to champ_231

champ_231 (the previous entry) is a digit-list counter with 20 digits: its score 2·W 20 5 + 7 is an Ackermann
function of fixed level about 20 (3↑^20 3 < σ). K1 builds its own levels: each rebuild turns the previous round's
result into the weight of a separator, and a separator of weight k unfolds into a process k levels deep (CHAIN k:
G k), so the level of the next Ackermann function is itself an Ackermann-level number. That is
one f_ω per round, two rounds before the halt: σ > f_ω(f_ω(2↑↑↑4)), against champ_231's f_21-level score. The
comparison 2·W 20 5 + 7 < σ is proved in Coq from champ_231's own definitions (`U`, `W` from
[`verify/Defs.v`](verify/Defs.v)), so K1 beats champ_231's exact score.

## 5. The Coq proof

[`kropitz/`](kropitz/) (busycoq `bd2e36f`, Coq 8.20.1, logical root `BB7`, shared with [`verify/`](verify/)). To check
the claims, read [`verify/Defs.v`](verify/Defs.v) (`ones`, `iter`, `arrow`, `U`, `W`), [`kropitz/KDefs.v`](kropitz/KDefs.v)
(the table `tmK1`), [`kropitz/KFun.v`](kropitz/KFun.v) (g0, G, the run's numbers, `sigmaK1`), the definition of
`fin_fgh` in [`kropitz/KBound.v`](kropitz/KBound.v) (textually as in `FGH/Ord.v`) and
[`kropitz/KStatement.v`](kropitz/KStatement.v), with busycoq's `TM.v`. It proves:

- `k1_table : String.length k1_string = 48 /\ forall q s, tmK1 (q, s) = parse_slot k1_string (st_idx q) (sym_idx s)`;
- `k1_halts : halts tmK1 c0`;
- `k1_halting_config : exists c, c0 -[ tmK1 ]->* c /\ halted tmK1 c /\ ones c sigmaK1`;
- `k1_score : forall c N, c0 -[ tmK1 ]->* c -> halted tmK1 c -> ones c N -> N = sigmaK1`;
- `k1_fgh : forall c N, ... -> fin_fgh (fin_fgh (arrow 3 2 4) (arrow 3 2 4)) (fin_fgh (arrow 3 2 4) (arrow 3 2 4)) < N /\ W0 + 4 = arrow 3 2 4`;
- `k1_beats_champ231 : forall c N, ... -> 2 * W 20 5 + 7 < N`;

and the same `k3_*` (score `sigmaK1`) and `k2_*` (score `sigmaK2 = 27 + 8 * Xh + 2 * A2`). `probe.v`, `probe2.v` and
`probe3.v` run `Print Assumptions` on each: "Closed under the global context" for all 18.

The layers:

- `K_*.v` (and `K2_*`, `K3_*`): 19 tape-level rules, generated by a symbolic executor with automatic crossing and
  loop lemmas (the same engine as the BB(9) entries). The rules whose separator weight is ≥ 1 are split into an
  entry, a loop over the weight (two inner families Y and Z, found from literal traces; their one-round lemmas `YR`,
  `ZR` are generated and iterated by hand in `KAbs.v`), and an exit.
- `KAbs.v`: the list configurations (`stk`, `Aconf`, `Aneg`) and the ten machine-level rules on them.
- `KFun.v`: g0 and G (G is sealed behind a `Qed` existence proof, so that its closed values, which are astronomically
  large, are never unfolded), `Ov`, and the run's numbers.
- `KRun.v`: STEP / CHAIN / OUT by induction on the weight, the rounds, and the run from step 1616.
- `KInit.v`: the 1616 (K3: 1508) start-up steps, executed one by one.
- `KMain.v`: halting, the halting configuration and its ones count; uniqueness of the score from
  [`verify/Uniq.v`](verify/Uniq.v).
- `KBound.v`, `KArrow.v`: the bounds above. `KStatement*.v`: the statements.

K2 and K3 use the same rule specifications (K2's with a 0 left of the head): their files are regenerated from them,
and the abstract layers are copies with the imports and that one cell changed.

## 6. Verification

- Coq: [`kropitz/`](kropitz/), CI job `bb7-kropitz` (`python3 check.py -j 4`: compiles the four shared files of
  `verify/` and the 51 files here, runs the three probes, requires 18 closed theorems and no
  Admitted/Axiom/admit/Parameter). A local clean build took 522 s at three files in parallel (sum of file times
  1205 s); `probe.log`, `probe2.log`, `probe3.log` are from it. In CI the job
  takes about 3 minutes (148 s for the build, sum of file times 436 s).
- Independent simulation: [`tools/k1_list_chk.py`](tools/k1_list_chk.py), a plain cell-by-cell simulator, checks the
  four list rules on random lists (and the halting ones count) for all three machines, and the start-up steps.
  Before the proof, the list machine was checked against a C++ simulator at every RF moment on random configurations
  with no mismatch, and the natural run was followed literally to 1.2·10^10 steps (through `2 5 1^3 9 1^3 5 1^65527 3 2`
  at step 8,592,434,684).
- Not yet reviewed by the bbchallenge community.

## 7. Credit

- **Machine**: found by Pavel Kropitz (November 2026, bbchallenge wiki, BB(7) page, with K2 and K3 listed as tied
  and the bound σ > f_ω²(2↑↑↑4), no proof).
- **Analysis, Coq proof and this write-up**: this project (the repository owner with Claude models as agents),
  2026-11-28/29. The machine had been in this project's BB(7) holdout pool, graded as a rebuild machine but never
  followed past its first round.
