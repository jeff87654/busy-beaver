(** * FGH_BB74: the BB(7,4) machine 3RD1LE2RA1LF_0LE2LE2RB2RD_1RF1RC2RB0LB_0RC0LD3RC2RA_1RC2LE1LG2RF_0LA0LD3LG1RZ_1LD2RA2LG0RB
    in the standard fast-growing hierarchy.

    The development (logical root TM74, ../BB74/verify, unchanged) proves BB74_score.fomega3_21_lt_sigma : f_omega3 21 < sigma, where
    f_omega n = knuth (S n) 2 (n + 3) = 2 ^(n+1) (n+3) is a Knuth-arrow function and f_omega1 n = f_omega^n(n)
    (and so on).  With FGH_Fk.FGH_le_Fk (f_(w+k)(y) <= F_k(y) for y >= 4, F_k the same Knuth-arrow functions):

      bb74_fgh : FGH (osucc (osucc (osucc omega))) 21 < sigma          i.e.  f_(w+3)(21) < sigma *)

From BB8 Require Import Ord KnuthFGH FGH_Fk.
From TM74 Require BB74_score BB74_run.
From Coq Require Import Lia PeanoNat.
Set Default Goal Selector "!".

Lemma knuth_same : forall n a b, TM74.BB74_score.knuth n a b = kn n a b.
Proof.
  induction n as [|n IH]; intros a b; [reflexivity |].
  change (TM74.BB74_score.knuth (S n) a b) with (Nat.iter b (TM74.BB74_score.knuth n a) 1).
  change (kn (S n) a b) with (Nat.iter b (kn n a) 1).
  apply iter_ext_fk. intro y. apply IH.
Qed.

Lemma f_omega_same : forall y, TM74.BB74_score.f_omega y = Fk 0 y.
Proof. intros y. unfold TM74.BB74_score.f_omega. cbn [Fk]. unfold F. apply knuth_same. Qed.

Lemma f_omega1_same : forall y, TM74.BB74_score.f_omega1 y = Fk 1 y.
Proof. intros y. unfold TM74.BB74_score.f_omega1. rewrite Fk_S. apply iter_ext_fk. exact f_omega_same. Qed.

Lemma f_omega2_same : forall y, TM74.BB74_score.f_omega2 y = Fk 2 y.
Proof. intros y. unfold TM74.BB74_score.f_omega2. rewrite Fk_S. apply iter_ext_fk. exact f_omega1_same. Qed.

Lemma f_omega3_same : forall y, TM74.BB74_score.f_omega3 y = Fk 3 y.
Proof. intros y. unfold TM74.BB74_score.f_omega3. rewrite Fk_S. apply iter_ext_fk. exact f_omega2_same. Qed.

(** f_(omega+3)(21) < sigma, from BB74_score.fomega3_21_lt_sigma : F_3(21) < sigma. *)
Theorem bb74_fgh : FGH (osucc (osucc (osucc omega))) 21 < TM74.BB74_run.sigma.
Proof.
  pose proof TM74.BB74_score.fomega3_21_lt_sigma as H.
  rewrite f_omega3_same in H.
  pose proof (FGH_le_Fk 3 21 ltac:(lia)) as H2. cbn [wk] in H2.
  lia.
Qed.

Print Assumptions bb74_fgh.
