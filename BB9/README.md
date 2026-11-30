# BB9/: 9 states, 2 symbols

## Current entry: Q9

    1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH1RZ

Found by Teruhashisama and Gemini (November 2026; the bbchallenge wiki lists it as claimed, with a Lean proof in the
finders' repository that was not checked here). Halts from the blank tape in state I reading 1 (I1 = `1RZ`, undefined
in the Coq files), so σ = N, the number of ones at the halt. Machine-checked, with the standard fast-growing hierarchy
and no axioms:

    f_(ω+1)(f_4(f_3(f_2(8)))) < σ        (q9_score)
    f_(ω+1)(3↑↑↑3) < σ                  (q9_score_arrow)
    graham(64) < σ                      (q9_score_graham64: Graham's number)
    graham(3↑↑↑3) < σ                   (q9_score_graham333)

No upper bound is proved. Q9's proved bound is f_(ω+1)-level, far above h003's f_ω⁷(12), the previous entry, but
there is no Coq comparison of the two scores, since h003 has no proved upper bound. Q9 does not beat the 10-state n1
([`../BB10/`](../BB10/)), whose proved bound f_(ω+1)((3T − 13)/7 − 2), T = 2↑^37 3, is larger.

- [`1RC1RA_..._1LG0LI_1LH1RZ.md`](1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH1RZ.md): the write-up
  (block encoding, local rules, epochs, the 3-adic descent that makes it halt after N1 + 3 rebuilds, the score,
  verification status, credit).
- [`verify_q9/`](verify_q9/): the Coq proofs (busycoq `bd2e36f`, Coq 8.20.1). To check the claims, read
  `q9/Q9Statement.v` and the definitions it names (`verify_q9/README.md`): `q9_table` (the table against a parse of
  the machine string), `q9_halts`, `q9_halting_config`, `q9_score`, `q9_score_arrow`, `q9_score_graham64`,
  `q9_score_graham333`. CI job `bb9-q9` builds it from scratch and requires seven closed `Print Assumptions` reports.

Q9's states A–G are the BB(7) entry before K1, champ_231 (`../BB7/`), with A and B exchanged; champ_231's halt C1 is
redirected (`0LH`) into two new states H and I.

## Superseded entries and proof bases

These stay in place: h003 is the previous entry, C7, f3_0RC and C04 are proof bases of h003 (and C04 of M8), and fw2's
files are reused by C04's tree.

| machine | entry | superseded by | why its files remain |
|---|---|---|---|
| [`1RB0RA_..._0LI---_1RI1RC`](1RB0RA_1LC1LF_1RD0LB_1RA1LE_0LH0LC_1RG1LD_0RG0RF_0LI---_1RI1RC.md) (h003): f_ω⁷(12) < σ and f_ω⁶(6·(2↑^13 3) + 2) < σ (`h003_lower7_12`, `h003_lower`); above M8's Coq upper bound (`h003_beats_m8_bound`) | 2026-10-22 (pull request #36) to 2026-11-29 | Q9 (f_(ω+1) level; no Coq comparison, since h003 has no proved upper bound) | Kept as published. [`verify_h003/`](verify_h003/): the Coq proofs (66 files, on an auxiliary 11-state machine that reuses C04's cascade and endgame, with files of `verify_c04/`, `verify_f3/` and `verify_c7/`, checked by `port_check.sh`), built in CI (job `bb9-h003`). |
| [`1RB0RA_..._0LI---_1LC0RA`](1RB0RA_1LC1LF_1RD0LB_1RA1LE_1LH0LC_1RG1LD_0RG0RF_0LI---_1LC0RA.md) (C7): f_ω⁶(12) < σ and f_ω⁵(2·(2↑^13 3)) < σ (`c7_lower6_12`, `c7_lower5`) | 2026-10-22 (pull request #32) | h003 (one f_ω higher) | [`verify_h003/`](verify_h003/) (h003's proof) reuses five of its files (`Res.v`, `KStep.v`, `Ones.v`, `G_pbab.v`, `G_pbc.v`, checked) and ports its `dev/Base.v` (h003's table rows) and `c7/Sim.v`; [`verify_c7/`](verify_c7/) is built in CI (job `bb9-c7`). |
| [`1RB0RA_..._0LI---_0RC1RF`](1RB0RA_1LC1LF_1RD0LB_1RA1LE_1LH0LC_1RG1LD_0RG0RF_0LI---_0RC1RF.md) (f3_0RC): f_ω(f_ω(6·(2↑^13 3) + 3)) < σ (`f3_beats_m8_bound`) | 2026-10-22, pull request #30 to #32 | C7 | The first 9-state machine proved above M8's upper bound. [`verify_c7/`](verify_c7/) and [`verify_h003/`](verify_h003/) run on variants of its auxiliary 11-state machine; `verify_h003/` reuses 38 of its files (33 byte-identical, 5 with the halting tape changed) and `verify_c7/` its `lib/`, `score/Score.v` and (with one table row changed) `dev/Base.v`; [`verify_f3/`](verify_f3/) is built in CI (job `bb9-f3`). |
| [`1RB0RA_..._1RI---_0RI0RF`](1RB0RA_1LC1LF_1RD0LB_1RA1LE_1LH0LC_0RG1LD_0LH1LH_1RI---_0RI0RF.md) (C04): f_ω³(12) < σ < f_ω³(13) (`c04_fgh3`), exact score | 2026-10-18 (pull request #24) to 2026-10-19 | M8 (8 states, the same score; [`../BB8/`](../BB8/README.md)) | The proof base of M8 ([`../BB8/verify_m8/`](../BB8/verify_m8/) builds on [`verify_c04/`](verify_c04/)), and of f3_0RC, C7 and h003 (ported files, checked). CI job `bb9-c04`. |
| [`1RB0RD_..._1RD1RI_1RZ1RA`](1RB0RD_1LC1LC_0RA0LB_1RE1RD_0LG0LF_1LE1LF_0RH1LG_1RD1RI_1RZ1RA.md) (fw2): f_ω(f_ω(465009)) < σ, exact score | 2026-10-17 (pull request #21) to 2026-10-18 | C04 (`c04_beats_fw2`) | Four of its files are copied into `verify_c04/lib/` (CI checks them byte for byte). [`verify_fw2/`](verify_fw2/): stage 1 in CI (job `bb9-fw2`); stage 2, the comparisons, about 2 h, checked locally. |
| [`1RB0RA_..._0RG0RE_0LH1RZ`](1RB0RA_1LC1LF_1RD0LB_1RA1LE_1LI0LC_1RG1LD_0RH0RF_0RG0RE_0LH1RZ.txt) (the 2026-10-07 record): σ = 3·(2↑^(6T−33) 8) + (54T + 26)/5 exactly, T = 2↑^13 3 | 2026-10-07 to 2026-10-17 | fw2 (`fw2_beats_record`) | **Superseded**, kept as published. [`verify/`](verify/) has its Coq proofs (one self-contained file, and the multi-file development with its twin); fw2's stage-2 comparison uses copies of them. Not built in CI. |

## Tools

- [`tools/fw2_writeup_chk.py`](tools/fw2_writeup_chk.py): an independent literal simulator that re-checks the rules
  of fw2's write-up on concrete instances and follows the first 2·10⁸ steps of its run.
