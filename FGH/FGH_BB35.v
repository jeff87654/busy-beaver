(** * FGH_BB35: the BB(3,5) machine 1RB3LB4LC2RA4LB_2LC3RB1LC2RA1RZ_3RB1LB3LC2RC4LC
    in the standard fast-growing hierarchy.

    The development (logical root TM35, ../BB35/verify, unchanged) proves BB35_score.fomega_lt_sigma : f_omega (knuth 15 2 5) < sigma, where
    f_omega n = knuth (S n) 2 (n + 3) = 2 ^(n+1) (n+3) is a Knuth-arrow function and f_omega1 n = f_omega^n(n)
    (and so on).  With FGH_Fk.FGH_le_Fk (f_(w+k)(y) <= F_k(y) for y >= 4, F_k the same Knuth-arrow functions):

      bb35_fgh : FGH omega (kn 15 2 5) < sigma          i.e.  f_w(2 ^15 5) < sigma *)

From BB8 Require Import Ord KnuthFGH FGH_Fk.
From TM35 Require BB35_score.
From Coq Require Import Lia PeanoNat.
Set Default Goal Selector "!".

Lemma knuth_same : forall n a b, TM35.BB35_score.knuth n a b = kn n a b.
Proof.
  induction n as [|n IH]; intros a b; [reflexivity |].
  change (TM35.BB35_score.knuth (S n) a b) with (Nat.iter b (TM35.BB35_score.knuth n a) 1).
  change (kn (S n) a b) with (Nat.iter b (kn n a) 1).
  apply iter_ext_fk. intro y. apply IH.
Qed.

Lemma f_omega_same : forall y, TM35.BB35_score.f_omega y = Fk 0 y.
Proof. intros y. unfold TM35.BB35_score.f_omega. cbn [Fk]. unfold F. apply knuth_same. Qed.

(** f_omega(2 ^15 5) < sigma, from BB35_score.fomega_lt_sigma : F(2 ^15 5) < sigma. *)
Theorem bb35_fgh : FGH omega (kn 15 2 5) < TM35.BB35_score.sigma.
Proof.
  pose proof TM35.BB35_score.fomega_lt_sigma as H.
  rewrite f_omega_same, knuth_same in H.
  assert (H4 : 4 <= kn 15 2 5) by (pose proof (ge_2b 15 5); lia).
  pose proof (FGH_le_Fk 0 (kn 15 2 5) H4) as H2. cbn [wk] in H2.
  lia.
Qed.

Print Assumptions bb35_fgh.
