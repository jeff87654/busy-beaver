(** * KMain.v : K2 halts from the blank tape, and the exact number of ones at the halt. *)
From BB7 Require Import Individual72.
From BB7 Require Import KDefs2 Defs Uniq K2_base KAbs2 KFun KRun2 KInit2.
From Coq Require Import Lia PeanoNat List.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

(** sigma = 28 + 8 Xh + 2 A2 with (KRun2.v)  W0 = G 1 (G 1 0),  A1 = 2 (W0 - 1),  W1 = G A1 ((G A1)^3 0),
    A2 = 2 (W1 - 1),  Xh = (G A2)^(W0 + 2) 0. *)

(** K2 holds one 1 fewer than K1 at the halt (the cell left of the head is 0). *)
Definition sigmaK2 : nat := 27 + 8 * Xh + 2 * A2.

Lemma reach_halt : c0 -->* Hcfg (2 * (Xh - 1)) A2 0 [].
Proof. eapply evstep_trans; [exact init_reach | exact run_from_1616]. Qed.

Lemma count1_app : forall a b, count1 (a ++ b) = count1 a + count1 b.
Proof. induction a; intros; simpl; [reflexivity | rewrite IHa; lia]. Qed.

Lemma count1_lpow : forall xs n, count1 (xs^^n) = n * count1 xs.
Proof. induction n; simpl; [reflexivity | rewrite count1_app, IHn; lia]. Qed.

Lemma Hcfg_ones : forall n j, ones (Hcfg n j 0 []) (35 + 4 * n + 2 * j).
Proof.
  intros. exists F, ([S0;S1;S0] ++ repeat S1 26 ++ [S1;S1;S1;S1]^^n ++ [S0;S1] ++ [S1] ++ [S1;S1]),
    ([S0;S1;S0;S1;S0;S1;S0] ++ [S1;S0;S1;S0]^^j), S1.
  split.
  - unfold Hcfg. cbn [stk]. rewrite !Str_app_assoc. reflexivity.
  - rewrite !count1_app, !count1_lpow. cbn. lia.
Qed.

Lemma Xh_pos : 1 <= Xh.
Proof. unfold Xh. apply O_pos. right. lia. Qed.

Theorem K2_halting_config : exists c, c0 -->* c /\ halted tm c /\ ones c sigmaK2.
Proof.
  exists (Hcfg (2 * (Xh - 1)) A2 0 []). split; [exact reach_halt |]. split; [apply Hcfg_halted |].
  pose proof Xh_pos as H.
  replace sigmaK2 with (35 + 4 * (2 * (Xh - 1)) + 2 * A2) by (unfold sigmaK2; lia).
  apply Hcfg_ones.
Qed.

Theorem K2_halts : halts tm c0.
Proof.
  destruct (with_counter reach_halt) as [n Hn].
  eapply halts_multistep; [| exact Hn].
  apply halted_halts. apply Hcfg_halted.
Qed.

Theorem K2_score : forall c N, c0 -->* c -> halted tm c -> ones c N -> N = sigmaK2.
Proof.
  destruct K2_halting_config as [c' [H1 [H2 H3]]]. exact (score_of tm c' _ H1 H2 H3).
Qed.
