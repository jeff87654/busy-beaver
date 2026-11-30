(** * FGH_BB73: the BB(7,3) machine 2RD1LE2RA_0LE2LE2RB_1RF1RC2RB_0RC0LG1LD_1RC2LE1LG_1RG0LA1RZ_1LD2RA2LG
    in the standard fast-growing hierarchy.

    The development (logical root TM73, ../BB73/verify, unchanged) proves BB73_score.fomega1_lt_sigma : f_omega1 11 < sigma, where
    f_omega n = knuth (S n) 2 (n + 3) = 2 ^(n+1) (n+3) is a Knuth-arrow function and f_omega1 n = f_omega^n(n)
    (and so on).  With FGH_Fk.FGH_le_Fk (f_(w+k)(y) <= F_k(y) for y >= 4, F_k the same Knuth-arrow functions):

      bb73_fgh : FGH (osucc omega) 11 < sigma          i.e.  f_(w+1)(11) < sigma *)

From BB8 Require Import Ord KnuthFGH FGH_Fk.
From TM73 Require BB73_score BB73_run.
From Coq Require Import Lia PeanoNat.
Set Default Goal Selector "!".

Lemma knuth_same : forall n a b, TM73.BB73_score.knuth n a b = kn n a b.
Proof.
  induction n as [|n IH]; intros a b; [reflexivity |].
  change (TM73.BB73_score.knuth (S n) a b) with (Nat.iter b (TM73.BB73_score.knuth n a) 1).
  change (kn (S n) a b) with (Nat.iter b (kn n a) 1).
  apply iter_ext_fk. intro y. apply IH.
Qed.

Lemma f_omega_same : forall y, TM73.BB73_score.f_omega y = Fk 0 y.
Proof. intros y. unfold TM73.BB73_score.f_omega. cbn [Fk]. unfold F. apply knuth_same. Qed.

Lemma f_omega1_same : forall y, TM73.BB73_score.f_omega1 y = Fk 1 y.
Proof. intros y. unfold TM73.BB73_score.f_omega1. rewrite Fk_S. apply iter_ext_fk. exact f_omega_same. Qed.

(** f_(omega+1)(11) < sigma, from BB73_score.fomega1_lt_sigma : F_1(11) < sigma. *)
Theorem bb73_fgh : FGH (osucc omega) 11 < TM73.BB73_run.sigma.
Proof.
  pose proof TM73.BB73_score.fomega1_lt_sigma as H.
  rewrite f_omega1_same in H.
  pose proof (FGH_le_Fk 1 11 ltac:(lia)) as H2. cbn [wk] in H2.
  lia.
Qed.

Print Assumptions bb73_fgh.
