# BB(6, 4)

## Current entry: loader3229's machine, 54-L plus one state (Coq proof by Hunyuan Hy4, contributed by loader3229)

```
1RB3LC1LD2RA_2RC1RF2LB2LB_1LD3RC1LE2RA_3RC0LB1LD3LD_3RC1LC3LE2RE_0LC0LB0LD1RZ
```

Found by loader3229 on 2026-11-17. Halts from the blank tape (F3 = `1RZ`, written over a 3). Machine-checked,
axiom-free, for σ the number of nonzero cells after the halting write:

    F_1^4(65536) < σ,   F_1(n) = F^n(n),  F(n) = 2 ↑^(n+1) (n + 3)    (BB64_bound.sigma_beats_four_f_omega1)

with F = `f_omega` and F_1 = `f_omega1` of the files (Knuth-arrow functions, not the FGH's f_ω and f_(ω+1)), and in
the fast-growing hierarchy (standard `Ord.v`):

    f_(ω+1)^4(65536) < σ                                              (FGH_BB64.bb64_fgh_four)

The exact σ is `2·m4 + k4 + 5`, where `(k4, m4)` is obtained by iterating `step_pair` four times with reservoir
lengths drawn from the run (not evaluated).

The machine is 54-L, the BB(5,4) entry of this repository (Argon's machine,
`1RB3LC1LD2RA_2RC1RZ2LB2LB_1LD3RC1LE2RA_3RC0LB1LD3LD_3RC1LC3LE2RE`), with the halting transition `B1 = 1RZ` changed
to `B1 = 1RF` and one extra state F (`F0 = 0LC, F1 = 0LB, F2 = 0LD, F3 = 1RZ`). All of 54-L's macro rules apply
verbatim up to its halting configuration; the new state F then drives four further sweep + `D_chain` rounds, each
rewriting a right-hand marker

    011 → 031 → 001 → 0131 → halt,

and each lifting the Knuth-arrow level. So, on paper, its σ is above 54-L's (this is not a Coq theorem here). The
bbchallenge wiki's Champions page (read 2026-11-29) does not list this machine; it lists a BB(6,4) machine by
roromachine14 with a runtime above f_(ω+1)^6(f_ω^14(16)), not independently verified, which is not compared here. Not
yet reviewed by the bbchallenge community.

- [`1RB3LC1LD2RA_2RC1RF2LB2LB_1LD3RC1LE2RA_3RC0LB1LD3LD_3RC1LC3LE2RE_0LC0LB0LD1RZ.md`](1RB3LC1LD2RA_2RC1RF2LB2LB_1LD3RC1LE2RA_3RC0LB1LD3LD_3RC1LC3LE2RE_0LC0LB0LD1RZ.md): the write-up.
- [`verify/`](verify/): the Coq proofs (busycoq `bd2e36f`, Coq 8.20.1). Built and probed in CI (job `bb64`), which
  requires 8 closed `Print Assumptions` reports.
- [`fgh/`](fgh/): byte-identical copies of [`../FGH/Ord.v`](../FGH/Ord.v) and [`../FGH/KnuthFGH.v`](../FGH/KnuthFGH.v)
  (logical root `BB8`), used by `verify/FGH_BB64.v`.
- [`tools/`](tools/): Python simulators and macro-rule checks (not part of the proof).

Machine by **loader3229**; Coq proof by **Hunyuan Hy4** (an AI model), contributed by loader3229 (#72); reviewed,
re-built and packaged here (CI job, documentation).

## What is proved

| theorem | file | statement |
| --- | --- | --- |
| `B_rule` | `BB64_rules.v` | `Bcfg (S k) n m r -->* Bcfg (S k) 0 (Nat.iter n (g k) m) r`: Ligocki's Theorem 3 |
| `B_sweep` | `BB64_rules.v` | the 54-L last sweep: `Bcfg 5 0 m 0^inf -->* Bcfg 1 0 1 (2^(2m+5) 0 1 1 0^inf)` |
| `D_step`, `D_chain` | `BB64_rules.v` | one 2-driven level lift and its iteration |
| `marker_011_031`, `marker_031_001`, `marker_001_0131` | `BB64_rules.v` | the three state-F marker rewrites |
| `final_halt` | `BB64_rules.v` | the halting marker `0 1 3 1` reaches `F> 3` (`F3 = None`) |
| `start_to_B5` | `BB64_rules.v` | the blank tape reaches `B(5,1,0) 0^inf` |
| `reaches_c_final` | `BB64_run.v` | `c0 -->* c_final`: the four-round run to the halting configuration |
| **`bb64_halts`** | **`BB64_run.v`** | **`halts tm c0`**: the machine halts from the blank tape |
| `final_cells_count`, `final_cells_all_nonblank` | `BB64_score.v` | `length final_cells = sigma`, all nonzero: the exact score count |
| `bb64_score_main` | `BB64_score.v` | halting and the score in one statement |
| `g_closed`, `g_iter_closed` | `BB64_bound.v` | Ligocki's closed form `2·g_(k+1)(m) + 4 = 2 ↑^k (2m+4)` |
| `step_pair_closed` | `BB64_bound.v` | `2·snd(step_pair(k,m)) + 4 = 2 ↑^(2m) (k+4)` |
| `dchain_lower` | `BB64_bound.v` | a `D_chain` of length `c` lifts the parameter by `f_omega^(c/2)` |
| **`sigma_beats_four_f_omega1`** | **`BB64_bound.v`** | **`f_omega1^4(2^16) < sigma`**: the Knuth-arrow bound |
| **`bb64_fgh_four`** | **`FGH_BB64.v`** | **`Nat.iter 4 (FGH (osucc omega)) (2^16) < sigma`**: the bound in the fast-growing hierarchy |

`knuth n a b` is Knuth's `a ↑^n b` with `a ↑^0 b = a·b` and `a ↑^(n+1) b = (a ↑^n b)^b 1`.

**No large number is ever evaluated.** `g 4`, `2 ↑^3 4` and the sealed constants `M1`, `P1`…`P4`, `Aseq` are kept
symbolic (`Opaque` / `sig`), so no tactic tries to normalise an astronomical `Nat.iter`.

## Build

    cd verify
    BUSYCOQ=/path/to/busycoq/verify ./compile_clean.sh

Needs Coq 8.20.1 and a busycoq checkout at commit `bd2e36f` (its `verify/` directory, with `Individual.vo` built).
The build, including `fgh/`, takes about two minutes. See [verify/README.md](verify/README.md).
