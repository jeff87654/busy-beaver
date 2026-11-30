# BB(7, 4)

## Current entry: loader3229's machine (Coq proof by Hunyuan Hy4, contributed by loader3229)

```
3RD1LE2RA1LF_0LE2LE2RB2RD_1RF1RC2RB0LB_0RC0LD3RC2RA_1RC2LE1LG2RF_0LA0LD3LG1RZ_1LD2RA2LG0RB
```

Found by loader3229 in November 2026. Halts from the blank tape (F3 = `1RZ`, written over a 3). Machine-checked,
axiom-free, for σ the number of nonzero cells after the halting write:

    σ = 2·mfin + 7,   mfin = m24 (below)                          (bb74_main)
    F_3(21) < σ,   F_(k+1)(n) = F_k^n(n),  F_0(n) = 2 ↑^(n+1) (n + 3)   (fomega3_21_lt_sigma)

with F_0, ..., F_3 = `f_omega`, `f_omega1`, `f_omega2`, `f_omega3` of the files (Knuth-arrow functions, not the FGH's
f_ω, ..., f_(ω+3)). In the fast-growing hierarchy (standard `Ord.v`, [`../FGH/`](../FGH/README.md), `bb74_fgh`):
f_(ω+3)(21) < σ.

This is the BB(7,4) champion of the bbchallenge wiki's Champions page (read 2026-11-29): loader3229, Nov 2026, runtime
above f_(ω+3)(21), "Claimed analysis by Hunyuan", not independently verified. The Coq proof here confirms that bound
for σ (and so, on paper, for the number of steps, which is at least σ). Not yet reviewed by the bbchallenge community.

- [`3RD1LE2RA1LF_0LE2LE2RB2RD_1RF1RC2RB0LB_0RC0LD3RC2RA_1RC2LE1LG2RF_0LA0LD3LG1RZ_1LD2RA2LG0RB.md`](3RD1LE2RA1LF_0LE2LE2RB2RD_1RF1RC2RB0LB_0RC0LD3RC2RA_1RC2LE1LG2RF_0LA0LD3LG1RZ_1LD2RA2LG0RB.md):
  the write-up.
- [`verify/`](verify/): the Coq proofs (busycoq `bd2e36f`, Coq 8.20.1). Built and probed in CI (job `bb74`), which
  requires 11 closed `Print Assumptions` reports; the FGH statement is in CI job `fgh`.
- [`tools/`](tools/): a simulator (`tm_sim.py`, `tm_lib.py`), the generator of `verify/BB74_start.v`
  (`gen_start_chunks.py`) and a project scaffold (`init_tm_project.py`); not part of the proof.

Machine by **loader3229**; Coq proof by **Hunyuan Hy4** (an AI model), contributed by loader3229 (#72); reviewed,
re-built and packaged here (FGH statement, CI job, documentation).

## Main results

| theorem | file | statement |
| --- | --- | --- |
| `bb74_halts` | `BB74_run.v` | `halts tm c0`: the machine halts from the blank tape |
| `reaches_final` | `BB74_run.v` | `c0 -->* c_final`, where state F reads the final 3 |
| `final_halted` | `BB74_run.v` | `halted tm c_final`: the configuration with `F3 = 1RZ` |
| `final_cells_count`, `final_cells_all_nonblank` | `BB74_run.v` | the tape after the halting write has `sigma = 2 * mfin + 7` nonzero cells |
| `fomega3_21_lt_sigma` | `BB74_score.v` | `f_omega3 21 < sigma`, i.e. F_3(21) < σ |
| `bb74_main` | `BB74_score.v` | all of the above, with `sigma = 2 * mfin + 7` |
| `B_rule`, `rule2`, `rule3a`, `rule3b`, `rule3c`, `halt_from_B` | `BB74_rules.v` | the BB(3,4)-style descent and the tail rules |
| `g_closed`, `round_closed`, `round_gt_fomega` | `BB74_score.v` | Knuth closed forms and the one-round lower bound |
| `FGH_BB74.bb74_fgh` | [`../FGH/FGH_BB74.v`](../FGH/FGH_BB74.v) | `FGH (osucc (osucc (osucc omega))) 21 < sigma`, i.e. f_(ω+3)(21) < σ |

`sigma = 2*mfin+7`, where `mfin = m24` is sealed behind a `sig` in `BB74_run.v`:

    m1  = round^2(6)
    m2  = next m1,  m3 = next m2
    m4  = gamma m3, ..., m24 = gamma m23       (21 gamma steps)
    next m  = round^(2m+2)(6)
    gamma m = next^(2m+3)(round^2 6)
    round m = desc (2m+2) (g_(2m+2)(0))

**No large number is ever evaluated.** `mfin`, `m1`…`m24`, `next`, `gamma` and `round` are opaque; all Knuth
expressions are manipulated symbolically.

## Build

    cd verify
    BUSYCOQ=/path/to/busycoq/verify ./compile_clean.sh

Needs Coq 8.20.1 and a busycoq checkout at commit `bd2e36f` (its `verify/` directory, with `Individual.vo` built).
The script compiles `BB74.v`, `Individual74.v`, `BB74_rules.v`, `BB74_start.v`, `BB74_run.v`, `BB74_score.v` and then
`probe.v` (about three minutes; `BB74_start.v` takes most of it). See [verify/README.md](verify/README.md).
