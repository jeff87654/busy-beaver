(** * FGH_BB83: the BB(8,3) machine 2LH1LE2RA_0LE2LE2RB_1RF1RC2RB_0RC0LD0RH_1RC2LE1LG_0LA0LD1RZ_1LD2RA2LG_2RD1LF1LG
    in the standard fast-growing hierarchy.

    The development (logical root TM83, ../BB83/verify, unchanged) proves BB83_score.fomega1_iter3_lt_sigma : f_omega1^3(f_omega^3 14) < sigma, where
    f_omega n = knuth (S n) 2 (n + 3) = 2 ^(n+1) (n+3) is a Knuth-arrow function and f_omega1 n = f_omega^n(n)
    (and so on).  With FGH_Fk.FGH_le_Fk (f_(w+k)(y) <= F_k(y) for y >= 4, F_k the same Knuth-arrow functions):

      bb83_fgh : f_(w+1)^3(f_w^3(14)) < sigma *)

From BB8 Require Import Ord KnuthFGH FGH_Fk.
From TM83 Require BB83_score BB83_run.
From Coq Require Import Lia PeanoNat.
Set Default Goal Selector "!".

Lemma knuth_same : forall n a b, TM83.BB83_score.knuth n a b = kn n a b.
Proof.
  induction n as [|n IH]; intros a b; [reflexivity |].
  change (TM83.BB83_score.knuth (S n) a b) with (Nat.iter b (TM83.BB83_score.knuth n a) 1).
  change (kn (S n) a b) with (Nat.iter b (kn n a) 1).
  apply iter_ext_fk. intro y. apply IH.
Qed.

Lemma f_omega_same : forall y, TM83.BB83_score.f_omega y = Fk 0 y.
Proof. intros y. unfold TM83.BB83_score.f_omega. cbn [Fk]. unfold F. apply knuth_same. Qed.

Lemma f_omega1_same : forall y, TM83.BB83_score.f_omega1 y = Fk 1 y.
Proof. intros y. unfold TM83.BB83_score.f_omega1. rewrite Fk_S. apply iter_ext_fk. exact f_omega_same. Qed.

(** f_(omega+1)^3(f_omega^3(14)) < sigma, from BB83_score.fomega1_iter3_lt_sigma : F_1^3(F^3(14)) < sigma. *)
Theorem bb83_fgh :
  Nat.iter 3 (FGH (osucc omega)) (Nat.iter 3 (FGH omega) 14) < TM83.BB83_run.sigma.
Proof.
  pose proof TM83.BB83_score.fomega1_iter3_lt_sigma as H.
  rewrite (iter_ext_fk _ _ 3 14 f_omega_same) in H.
  rewrite (iter_ext_fk _ _ 3 _ f_omega1_same) in H.
  pose proof (iter_FGH_le_Fk 0 3 14 14 ltac:(lia) (le_n 14)) as Hin. cbn [wk] in Hin.
  assert (H14 : 14 <= Nat.iter 3 (FGH omega) 14).
  { apply it_infl. intro z. apply (FGH_wk_infl 0 z). }
  pose proof (iter_FGH_le_Fk 1 3 (Nat.iter 3 (FGH omega) 14) (Nat.iter 3 (Fk 0) 14)
                ltac:(lia) Hin) as Hout.
  cbn [wk] in Hout.
  lia.
Qed.

Print Assumptions bb83_fgh.
