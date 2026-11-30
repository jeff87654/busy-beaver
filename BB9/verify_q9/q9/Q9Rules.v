(** * Q9 block rules at TM level (proves [all_rules] of Q9Defs.v) *)

From Q9 Require Import Q9Defs Q9Start Q9Lem.
From BB8 Require Import Individual92.
From Coq Require Import Lia PeanoNat List.
Import ListNotations.
Set Default Goal Selector "!".

Lemma R0_ok : rule_R0.
Proof.
  unfold rule_R0. intros i x d R Hi.
  rewrite blk_cons, rb_zeros, blk_twos. cbn [rblocks].
  replace (3 * x + 6 - 2 * i) with (3 + 3 * x + 3 - 2 * i) by lia.
  fw (L1 x 3). fin (R0T i (3 + 3 * x) d (rblocks R) ltac:(lia)).
Qed.

Lemma R1_ok : rule_R1.
Proof.
  unfold rule_R1. intros x d R.
  rewrite blk_cons, blk_cons. cbn [rblocks].
  fw (L1 x 3). cbn [lpow app Str_app].
  replace ([1]^^(3 + 3 * x) *> const 0) with ([1]^^(2 + (3 * x + 1)) *> 0 >> const 0)
    by (rewrite zero_const; do 2 f_equal; lia).
  fw (PASSn 2).
  fw (P3a (3 * x + 1) 1).
  replace (3 * x + 1 + 4) with (4 + (3 * x + 1)) by lia.
  fw (PASSn 4 (3 * x + 1) (1 >> const 0)). rewrite pow1_S2.
  fw (P3a (3 * x + 1) 3).
  rewrite p01_cons.
  fw P3b. fw (P4 (0 >> 1 >> 1 >> const 0)). fw P5xc.
  fw (L1 1 2).
  replace (S (3 * x + 1 + 4)) with (3 * x + 4 + 2) by lia.
  fin (R0T 0 5 (3 * x + 4) (0 >> 0 >> [1]^^d *> rblocks R) ltac:(lia)).
Qed.

Lemma R2_ok : rule_R2.
Proof.
  unfold rule_R2. intros x d R Hx.
  fw (HC 0 x d R ltac:(lia)).
  replace (3 * x + 4 - 2 * 0) with (3 * x + 2 + 2) by lia.
  fin (TLR2 (3 * x + 2) (0 >> 0 >> [1]^^d *> rblocks R)).
Qed.

Lemma K2_ok : rule_K2.
Proof.
  unfold rule_K2. intros x d R Hx.
  fw (HC 1 x d R ltac:(lia)).
  replace (3 * x + 4 - 2 * 1) with (3 * x + 2) by lia.
  fin TL.
Qed.

Lemma R3_ok : rule_R3.
Proof.
  unfold rule_R3. intros k x d R Hk Hkx.
  destruct k as [|[|[|j]]]; try lia.
  fw (HC (S (S j)) x d R ltac:(lia)).
  replace (3 * x + 4 - 2 * S (S j)) with (3 * x + 6 - 2 * S (S (S j))) by lia.
  rewrite (blk_cons 13). cbn [rblocks]. replace (S (S (S j)) - 3) with j by lia.
  rewrite rb_twos. cbn [rblocks]. rewrite <- sh0011.
  fin TL.
Qed.

Lemma X1_ok : rule_X1.
Proof.
  unfold rule_X1. intros x d R.
  rewrite blk_cons, blk_cons. cbn [rblocks].
  replace (9 * x + 26) with (2 + 3 * S (3 * x + 6) + 3 - 2 * 0) by lia.
  fw (L1 x 3).
  replace ([1]^^(3 + 3 * x) *> const 0) with ([1]^^(2 + (3 * x + 1)) *> 0 >> const 0)
    by (rewrite zero_const; do 2 f_equal; lia).
  fw (PASSn 2).
  fw (P3a (3 * x + 1) 1).
  replace (3 * x + 1 + 4) with (2 + (3 * x + 3)) by lia.
  fw (PASSn 2 (3 * x + 3) (1 >> const 0)).
  replace (d + 4) with (S (d + 3)) by lia.
  fw (P3a (3 * x + 3) 1).
  replace (d + 3) with (S (d + 2)) by lia.
  fw (P3b (3 * x + 3 + 4) (1 >> 1 >> const 0)).
  replace (3 * x + 3 + 4) with (S (3 * x + 6)) by lia.
  fw P5xc.
  fw (L1 (S (3 * x + 6)) 2).
  fin (R0T 0 (2 + 3 * S (3 * x + 6)) d (rblocks R) ltac:(lia)).
Qed.

Lemma H_ok : rule_H.
Proof.
  unfold rule_H, halt_cfg. intros x d R.
  rewrite blk_cons. cbn [rblocks].
  replace (3 * x + 8) with (S (3 * x + 3 + 4)) by lia.
  fw (L1 x 3).
  replace ([1]^^(3 + 3 * x) *> const 0) with ([1]^^(2 + (3 * x + 1)) *> 0 >> const 0)
    by (rewrite zero_const; do 2 f_equal; lia).
  fw (PASSn 2).
  fw (P3a (3 * x + 1) 1).
  replace (3 * x + 1 + 4) with (2 + (3 * x + 3)) by lia.
  fw (PASSn 2 (3 * x + 3) (1 >> const 0)).
  fw (P3a (3 * x + 3) 1).
  replace (3 * x + 3 + 4) with (4 + (3 * x + 3)) by lia.
  fw (PASSn 4 (3 * x + 3) (1 >> 1 >> const 0)).
  rewrite pow1_S2.
  fw (P3a (3 * x + 3) 3).
  rewrite p01_cons.
  fw P3b.
  fw (P4 (0 >> 1 >> 1 >> 1 >> const 0)).
  replace (4 + (3 * x + 3)) with (3 * x + 3 + 4) by lia.
  fin HALTE.
Qed.

Lemma T_ok : rule_T.
Proof.
  unfold rule_T. intros k y Hk Hky.
  destruct k as [|[|[|j]]]; try lia.
  assert (Hm : exists m, 3 * y + 1 - S (S (S j)) = S m) by (exists (3 * y - S (S (S j))); lia).
  destruct Hm as [m Hm]. rewrite Hm.
  rewrite blk_cons, rb_zeros. cbn [rblocks]. rewrite zz.
  fw (L1 (2 * y) 3).
  replace ([1]^^(3 + 3 * (2 * y)) *> const 0) with ([1]^^(2 * S (S (S j)) + 2 + (2 * m + 1)) *> 0 >> const 0)
    by (rewrite zero_const; do 2 f_equal; lia).
  fw (PASSn (2 * S (S (S j)) + 2) (2 * m + 1) (const 0)).
  replace (2 * S (S (S j)) + 2) with (S (S (2 * S (S (S j))))) by lia.
  fw (P3a (2 * m + 1) (S (2 * S (S (S j))))).
  rewrite p01_cons.
  replace (2 * m + 1 + 4) with (S (2 * (m + 2))) by lia.
  fw (PASSc (S (2 * (m + 2))) (1 >> [0;1]^^(2 * S (S (S j))) *> const 0)).
  fw PEc.
  rewrite p01_S, !p01_2.
  fw (P4n (m + 2) (0 >> 1 >> 1 >> [0;1;0;1]^^(S (S (S j))) *> const 0)).
  replace (m + 2) with (S (S m)) by lia.
  fw (MID (S (S j)) (0 >> 0 >> [1;1;0;0]^^(S m) *> 1 >> const 0)).
  rewrite (blk_cons 13). cbn [rblocks]. replace (S (S (S j)) - 3) with j by lia.
  rewrite rb_twos. cbn [rblocks]. rewrite rb_twos. cbn [rblocks]. rewrite <- !sh0011.
  fin TL.
Qed.

Theorem all_rules_ok : all_rules.
Proof.
  unfold all_rules.
  exact (conj R0_ok (conj R1_ok (conj R2_ok (conj K2_ok (conj R3_ok (conj X1_ok (conj T_ok (conj H_ok start_ok)))))))).
Qed.

Print Assumptions all_rules_ok.
