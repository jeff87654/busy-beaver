# BB(3, 5)

## Current entry: Racheline's machine (Coq proof by MiniMax, contributed by loader3229)

```
1RB3LB4LC2RA4LB_2LC3RB1LC2RA1RZ_3RB1LB3LC2RC4LC
```

Halts from the blank tape (B4 = `1RZ`, written over a 4). Machine-checked, axiom-free, for σ the number of nonzero
cells after the halting write:

    σ = 2 ↑^0 (2 ↑^1 (… (2 ↑^(2g + 15) 4) …))      (sigma_closed; 2g + 16 levels, 2g + 4 = 2 ↑^15 5)
    F(2 ↑^15 5) < σ,   F(n) = 2 ↑^(n+1) (n + 3)    (fomega_lt_sigma; `f_omega` of the files, a Knuth-arrow function)

In the fast-growing hierarchy (standard `Ord.v`, [`../FGH/`](../FGH/README.md), `bb35_fgh`): f_ω(2↑^15 5) < σ.

The machine was constructed by Racheline in 2024 from the BB(3,4) champion: it agrees with it on the symbols 0 to 3,
and where the BB(3,4) champion halts (A2 = `1RZ`), this machine writes a 4 (A2 = `4LC`) and runs a second descent.
The bbchallenge wiki's BB(3,5) page lists it with a runtime above f_ω(2↑^15 5); the wiki's Champions page (read
2026-11-29) lists a newer BB(3,5) machine by roromachine14, with a runtime above f_ω^4(2↑^4 4), not independently
verified, which is not compared here. Not yet reviewed by the bbchallenge community.

- [`1RB3LB4LC2RA4LB_2LC3RB1LC2RA1RZ_3RB1LB3LC2RC4LC.md`](1RB3LB4LC2RA4LB_2LC3RB1LC2RA1RZ_3RB1LB3LC2RC4LC.md): the
  write-up (table, rules, the run, the score).
- [`verify/`](verify/): the Coq proofs (busycoq `bd2e36f`, Coq 8.20.1). Built and probed in CI (job `bb35`), which
  requires 35 closed `Print Assumptions` reports; the FGH statement is in CI job `fgh`.
- [`tools/`](tools/): Python simulators and macro scanners used to find and cross-check the rules (not part of the
  proof).

Coq proof by **MiniMax** (an AI model), contributed by **loader3229** (#72); reviewed, re-built and packaged here
(FGH statement, CI job, documentation).

## The main results

| theorem | file | statement |
| --- | --- | --- |
| `bb35_halts` | `BB35_run.v` | `halts tm c0`: the machine halts from the blank tape |
| `reaches_final` | `BB35_run.v` | `c0 -->* c_final`, where `c_final = ([3]^^(2 * mfin + 3) *> const 0) {{B}}> (4 >> const 0)` is state B reading the 4 after the block of threes |
| `final_halted` | `BB35_run.v` | `halted tm c_final`: that configuration is the halting one (`B4 = 1RZ`) |
| `final_cells_count`, `final_cells_all_nonblank` | `BB35_score.v` | the final tape has `sigma = 2 * mfin + 4` nonzero cells |
| `sigma_closed` | `BB35_score.v` | `sigma = aw 0 (2 * g15 + 16) 4`, the nested Knuth expression `2 ↑^0 (2 ↑^1 (… (2 ↑^(2g15+15) 4) …))` |
| `sigma_gt_fomega` | `BB35_score.v` | `F(K) < sigma` with `K = 2 * g15 + 4` |
| `fomega_lt_sigma` | `BB35_score.v` | `f_omega (knuth 15 2 5) < sigma`, i.e. F(2 ↑^15 5) < σ |
| `bb35_main` | `BB35_score.v` | all of the above in one statement |
| `B_rule` | `BB35_rules.v` | `B(k,n,m) R -->* B(k,0,g_(k-1)^n(m)) R`: Ligocki's Theorem 3, proved by double induction |
| `rule1` | `BB35_rules.v` | `B(k,0,m) 2 -->* B(k+2m+1,0,0) 4` |
| `rule2` | `BB35_rules.v` | `B(k,0,m) 4 -->* B(k-1,2m+2,0) 4` (k ≥ 2) |
| `rule3` | `BB35_rules.v` | `B(1,0,m) 4 -->* 3^(2m+3) B> 4`, and then the machine halts |
| `g_closed` | `BB35_score.v` | `2 g_(k+1)(m) + 4 = 2 ↑^k (2m+4)`: the closed form of the `g` hierarchy |
| `g_iter_closed` | `BB35_score.v` | `2 g_k^n(0) + 4 = 2 ↑^k (n+2)` |
| `FGH_BB35.bb35_fgh` | [`../FGH/FGH_BB35.v`](../FGH/FGH_BB35.v) | `FGH omega (kn 15 2 5) < sigma`, i.e. f_ω(2↑^15 5) < σ |

`knuth n a b` is Knuth's `a ↑^n b` with `a ↑^0 b = a·b` and `a ↑^(n+1) b = (a ↑^n b)^b 1`. `f_omega n = 2 ↑^(n+1) (n+3)`
is a Knuth-arrow function, not the fast-growing hierarchy's f_ω; `KnuthFGH.fw_le_F` (f_ω(n) ≤ F(n) for n ≥ 4) turns
the bound into `bb35_fgh`.

**No large number is ever evaluated.** `g 15` unfolds to an exponentially large term, and `2 ↑^15 5` is beyond any
arithmetic. Both are kept symbolic: `g15` is sealed, and `knuth 15 2 5` is only ever manipulated by rewriting. See
[verify/coq_quirks.md](verify/coq_quirks.md).

## Build

    cd verify
    BUSYCOQ=/path/to/busycoq/verify ./compile_clean.sh

Needs Coq 8.20.1 and a busycoq checkout at commit `bd2e36f` (its `verify/` directory, with `Individual.vo` built).
The build takes about two minutes (`BB35_start.v` is the longest file). See [verify/README.md](verify/README.md).
