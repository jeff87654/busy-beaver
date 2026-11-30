# BB(8, 3)

## Current entry: loader3229's machine (Coq proof by Hunyuan Hy4, contributed by loader3229)

```
2LH1LE2RA_0LE2LE2RB_1RF1RC2RB_0RC0LD0RH_1RC2LE1LG_0LA0LD1RZ_1LD2RA2LG_2RD1LF1LG
```

Found by loader3229 in November 2026, as an 8-state refinement of the BB(7,3) machine in [`../BB73/`](../BB73/README.md).
Halts from the blank tape (F2 = `1RZ`, written over a 2). Machine-checked, axiom-free, for σ the number of nonzero
cells after the halting write:

    σ = 2·mfin + 7,   mfin = m5 (below)                              (bb83_main)
    F_1^3(F^3(14)) < σ,   F_1(n) = F^n(n),  F(n) = 2 ↑^(n+1) (n + 3)   (fomega1_iter3_lt_sigma)

with F = `f_omega` and F_1 = `f_omega1` of the files (Knuth-arrow functions, not the FGH's f_ω and f_(ω+1)). In the
fast-growing hierarchy (standard `Ord.v`, [`../FGH/`](../FGH/README.md), `bb83_fgh`): f_(ω+1)^3(f_ω^3(14)) < σ.

This is the BB(8,3) champion of the bbchallenge wiki's Champions page (read 2026-11-29): loader3229, Nov 2026, runtime
above f_(ω+1)^3(f_ω^3(14)), "Claimed analysis by Hunyuan", not independently verified. The Coq proof here confirms
that bound for σ (and so, on paper, for the number of steps, which is at least σ). Not yet reviewed by the bbchallenge
community.

- [`2LH1LE2RA_0LE2LE2RB_1RF1RC2RB_0RC0LD0RH_1RC2LE1LG_0LA0LD1RZ_1LD2RA2LG_2RD1LF1LG.md`](2LH1LE2RA_0LE2LE2RB_1RF1RC2RB_0RC0LD0RH_1RC2LE1LG_0LA0LD1RZ_1LD2RA2LG_2RD1LF1LG.md):
  the write-up.
- [`verify/`](verify/): the Coq proofs (busycoq `bd2e36f`, Coq 8.20.1). Built and probed in CI (job `bb83`), which
  requires 11 closed `Print Assumptions` reports; the FGH statement is in CI job `fgh`.
- [`tools/`](tools/): a simulator (`tm_sim.py`, `tm_lib.py`), the generator of `verify/BB83_start.v`
  (`gen_start_chunks.py`) and a project scaffold (`init_tm_project.py`); not part of the proof.

Machine by **loader3229**; Coq proof by **Hunyuan Hy4** (an AI model), contributed by loader3229 (#72); reviewed,
re-built and packaged here (FGH statement, CI job, documentation).

## Main results

| theorem | file | statement |
| --- | --- | --- |
| `bb83_halts` | `BB83_run.v` | `halts tm c0`: the machine halts from the blank tape |
| `reaches_final` | `BB83_run.v` | `c0 -->* c_final`, where state F reads the final 2 |
| `final_halted` | `BB83_run.v` | `halted tm c_final`: the configuration with `F2 = 1RZ` |
| `final_cells_count`, `final_cells_all_nonblank` | `BB83_run.v` | the tape after the halting write has `sigma = 2 * mfin + 7` nonzero cells |
| `fomega1_iter3_lt_sigma` | `BB83_score.v` | `f_omega1^3(f_omega^3 14) < sigma`, i.e. F_1^3(F^3(14)) < σ |
| `bb83_main` | `BB83_score.v` | all of the above, with `sigma = 2 * mfin + 7` |
| `B_rule`, `rule2`, `rule3a`, `rule3b`, `halt_from_B` | `BB83_rules.v` | the BB(3,4)-style descent and the tail rules |
| `g_closed`, `round_closed`, `round_gt_fomega` | `BB83_score.v` | Knuth closed forms and the one-round lower bound |
| `FGH_BB83.bb83_fgh` | [`../FGH/FGH_BB83.v`](../FGH/FGH_BB83.v) | `Nat.iter 3 (FGH (osucc omega)) (Nat.iter 3 (FGH omega) 14) < sigma` |

`sigma = 2*mfin+7`, where `mfin = m5` is sealed behind a `sig` in `BB83_run.v`:

    m1 = round^3(6)
    m2 = next m1,  m3 = next m2,  m4 = next m3,  m5 = next m4
    next m = round^(2m+2)(6)
    round m = desc (2m+2) (g_(2m+2)(0))

**No large number is ever evaluated.** `mfin`, `m1`…`m5`, `next` and `round` are opaque; all Knuth expressions are
manipulated symbolically.

## Build

    cd verify
    BUSYCOQ=/path/to/busycoq/verify ./compile_clean.sh

Needs Coq 8.20.1 and a busycoq checkout at commit `bd2e36f` (its `verify/` directory, with `Individual.vo` built).
The script compiles `BB83.v`, `Individual83.v`, `BB83_rules.v`, `BB83_start.v`, `BB83_run.v`, `BB83_score.v` and then
`probe.v` (about a minute and a half). See [verify/README.md](verify/README.md).
