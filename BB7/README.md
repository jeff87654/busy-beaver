# BB7/: 7 states, 2 symbols

## Current entry: Kropitz's K1 and its siblings K2, K3

    1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LG1RZ_0LC1RB      (K1)
    1RB0LC_1LC1RA_1RE0LD_0RB0LG_0RF0RC_1LA1RZ_0LC1RB      (K2, E0 = 0RF, F0 = 1LA)
    1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1RA1RZ_0LC1RB      (K3, F0 = 1RA)

A list machine whose rebuilds turn each round's result into the depth of the next round (Pavel Kropitz, November 2026,
bbchallenge wiki). Machine-checked, with no axioms, for all three machines: the machine halts from the blank tape
(`k1_halts`), every halting configuration reached from the blank tape holds exactly σ = 28 + 8·Xh + 2·A2 ones, where
Xh and A2 are explicit numbers (`k1_score`; K3 the same, K2 one fewer), and

    f_ω(f_ω(2↑↑↑4)) < σ                          (k1_fgh)
    2·W 20 5 + 7 < σ                             (k1_beats_champ231: champ_231's exact score)

The wiki lists the three machines as tied; the proof gives σ(K2) = σ(K1) − 1. Not yet reviewed by the bbchallenge
community.

- [`1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LG1RZ_0LC1RB.md`](1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LG1RZ_0LC1RB.md): the
  write-up (the list configurations and rules, the run with its two rebuilds, the exact score, the bounds, the
  relation to champ_231, the Coq proof, verification, credit).
- [`kropitz/`](kropitz/README.md): the Coq proofs (busycoq `bd2e36f`, Coq 8.20.1; logical root `BB7`, with
  `verify/`'s `Defs.v` and `Uniq.v`). Read `KStatement.v`. About 2.5 minutes in CI (four files at a time) and 9 minutes on a local Windows machine at three;
  built and probed in CI (job `bb7-kropitz`), which requires 18 closed `Print Assumptions` reports.
- [`tools/k1_list_chk.py`](tools/k1_list_chk.py): an independent literal simulator that re-checks the list rules on
  random lists, the halting ones count and the start-up, for all three machines.

The machines were found by Pavel Kropitz; the analysis, the Coq proof and the write-up are this project's
(2026-11-29).

## Previous entry: champ_231 and its twin champ_232 (beaten by K1)

    1RB0RG_1RC1RB_0RD---_0LE0LD_0LF1LE_1RA1LF_0LD0RB      (champ_231)
    1RB0RG_1RC1RB_0RD---_0LE0LD_0LF1LE_1RA1LF_1LC0RB      (champ_232, G0 = 1LC)

A digit-list counter of the same family as the May 2025 BB(7) champion `1RB0RA_1LC1LF_1RD0LB_1RA1LE_1RZ0LC_1RG1LD_0RG0RF`
(Pavel Kropitz, May 2025; analysis by Shawn Ligocki), with 20 digits instead of 12 and an accumulator that triples
instead of doubling. Machine-checked, with no axioms, for both machines: the machine halts from the blank tape
(`c231_halts`), every halting configuration reached from the blank tape holds exactly σ = 2·W 20 5 + 7 ones, where W is
an explicit recursion (`c231_score`), and

    3↑^20 3 < σ                                   (c231_lower)
    3·(2↑^13 3) + 22 < σ,  2↑^11 (2↑^11 3) < σ   (c231_beats_bb7_champion)

The two numbers on the second line are the May 2025 champion's score by our analysis and the bbchallenge wiki's lower
bound for it. Not yet reviewed by the bbchallenge community. K1's score is above 2·W 20 5 + 7 (`k1_beats_champ231`).

- [`1RB0RG_1RC1RB_0RD---_0LE0LD_0LF1LE_1RA1LF_0LD0RB.md`](1RB0RG_1RC1RB_0RD---_0LE0LD_0LF1LE_1RA1LF_0LD0RB.md): the
  write-up (the configurations and rules, the run, the exact score, the bounds, a side-by-side comparison with
  Ligocki's analysis of the champion, champ_232, the Coq proof, verification status, credit).
- [`verify/`](verify/): the Coq proofs (busycoq `bd2e36f`, Coq 8.20.1). Read `Defs.v` and `Statement.v`. About 25
  minutes to compile (two start-up files take most of it); built and probed in CI (job `bb7`), which requires six
  closed `Print Assumptions` reports from each of `probe231.v` and `probe232.v`.
- [`tools/c231_chk.py`](tools/c231_chk.py): an independent literal simulator that re-checks the start, the rules
  D / Bk / E with their exact step counts on a grid, the halting ones count and the preconditions, for both machines.

The machines were found by Argon (a Google Gemini model run by the repository owner) in this project's scan of the
bbchallenge BB(7) holdout list; the checks, the Coq proof and the write-up are this project's (2026-10-22).

## Decided holdouts

[`holdouts/`](holdouts/README.md): 131 machines from the bbchallenge BB(7) holdout list proved in Coq never to halt
(`~ halts tm c0`, no axioms). Seven have individual arguments: `1RB1LD_1RC0RF_0LA0RA_0LA0LE_1LA0LG_0LA---_1RD1LG`,
`1RB0RC_1RC0RA_1LD0LB_1LE0LA_0LF---_1RC0LG_1LF1LA`, `1RB1RE_1LC0RA_1RF0RD_1LC0LE_1LD0LC_1RG0RE_0RB---`,
`1RB1RE_1RC1RA_0LD1LE_1RE1LE_0RG0RF_---0LG_1LC1RA`, `1RB1RF_0LC1LD_1RD1LD_0RE0RG_1LB1RF_1RA1RD_---0LE`,
`1RB---_0RC0RA_0RD1LG_0LE1RC_1RF0LF_1LE1LD_0LD0LB` and `1RB---_0RC0RA_0RD1LG_0LE1RC_1RF0LF_1LE1LD_0RD0LB`. The other
124 are digit-list machines with one shared proof scheme (count-down, borrow and rebuild rules plus an inductive
invariant). The README explains the arguments; `holdouts/verify/check.py` checks every proof (CI job `bb7-holdouts`).

Superseded: champ_231 / champ_232 (above), now beaten by K1.
