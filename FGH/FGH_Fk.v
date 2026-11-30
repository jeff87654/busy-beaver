(** * FGH_Fk: the Knuth-arrow functions F_k of the multi-symbol files against the standard f_(omega+k).

    The developments BB35, BB64, BB73, BB74, BB83 (and BB54) state their bounds with the Knuth-arrow function
      F n = 2 ^(n+1) (n+3)       (their [f_omega], = [kn (S n) 2 (n + 3)])
    and its diagonal iterates F_(k+1) n = F_k^n(n) (their [f_omega1], [f_omega2], [f_omega3]).  Here, for every k,

      FGH_le_Fk : 4 <= y -> f_(omega+k)(y) <= F_k(y)

    in the FGH of Ord.v (f_omega = [FGH omega], f_(omega+k+1)(n) = f_(omega+k)^n(n), [FGH_osucc]), from
    KnuthFGH.fw_le_F (the case k = 0), together with the monotonicity of each F_k.  So every lower bound on sigma
    stated with F_k is also one with f_(omega+k). *)

From BB8 Require Import Ord KnuthFGH.
From Coq Require Import Lia PeanoNat.
Set Default Goal Selector "!".

Definition F (n : nat) : nat := kn (S n) 2 (n + 3).

Fixpoint Fk (k : nat) : nat -> nat :=
  match k with
  | 0 => F
  | S k' => fun n => Nat.iter n (Fk k') n
  end.

(** omega + k *)
Fixpoint wk (k : nat) : ord :=
  match k with
  | 0 => omega
  | S k' => osucc (wk k')
  end.

Lemma nf_wk : forall k, nf (wk k).
Proof. induction k as [|k IH]; [apply nf_omega | apply nf_osucc; exact IH]. Qed.

Lemma FGH_wk_S : forall k n, FGH (wk (S k)) n = Nat.iter n (FGH (wk k)) n.
Proof. intros k n. apply FGH_osucc. apply nf_wk. Qed.

Lemma F_mono : forall a b, a <= b -> F a <= F b.
Proof. intros a b H. unfold F. apply mono_kb; lia. Qed.

Lemma F_infl : forall x, x <= F x.
Proof. intros x. unfold F. pose proof (ge_2b (S x) (x + 3)). lia. Qed.

Lemma Fk_mono_infl : forall k,
  (forall a b, a <= b -> Fk k a <= Fk k b) /\ (forall x, x <= Fk k x).
Proof.
  induction k as [|k [Hm Hi]].
  - split; [exact F_mono | exact F_infl].
  - split.
    + intros a b H. cbn [Fk].
      eapply Nat.le_trans; [apply it_mono_x; [exact Hm | exact H] |].
      assert (E : Nat.iter b (Fk k) b = Nat.iter (b - a) (Fk k) (Nat.iter a (Fk k) b))
        by (rewrite <- iter_add'; f_equal; lia).
      rewrite E. apply it_infl. exact Hi.
    + intros x. cbn [Fk]. apply it_infl. exact Hi.
Qed.

Lemma Fk_mono : forall k a b, a <= b -> Fk k a <= Fk k b.
Proof. intros k. exact (proj1 (Fk_mono_infl k)). Qed.

Lemma Fk_infl : forall k x, x <= Fk k x.
Proof. intros k. exact (proj2 (Fk_mono_infl k)). Qed.

Lemma FGH_wk_infl : forall k y, y <= FGH (wk k) y.
Proof. intros k y. apply FGH_ge. apply nf_wk. Qed.

Theorem FGH_le_Fk : forall k y, 4 <= y -> FGH (wk k) y <= Fk k y.
Proof.
  induction k as [|k IH]; intros y Hy.
  - cbn [wk Fk]. apply fw_le_F. exact Hy.
  - rewrite FGH_wk_S. cbn [Fk].
    apply (it_le_ge1 (Fk k) (FGH (wk k)) 4 (Fk_mono k) IH).
    + intros z Hz. eapply Nat.le_trans; [exact Hz | apply FGH_wk_infl].
    + exact Hy.
Qed.

(** Iterates: g^n(x) <= f^n(x') for g = f_(omega+k), f = F_k, 4 <= x <= x'. *)
Theorem iter_FGH_le_Fk : forall k n x x', 4 <= x -> x <= x' ->
  Nat.iter n (FGH (wk k)) x <= Nat.iter n (Fk k) x'.
Proof.
  intros k n x x' Hx Hxx.
  eapply Nat.le_trans.
  - apply (it_le_ge1 (Fk k) (FGH (wk k)) 4 (Fk_mono k) (FGH_le_Fk k)).
    + intros z Hz. eapply Nat.le_trans; [exact Hz | apply FGH_wk_infl].
    + exact Hx.
  - apply it_mono_x; [exact (Fk_mono k) | exact Hxx].
Qed.

(** Pointwise equality of iterates, for the entries' own copies of F_k. *)
Lemma iter_ext_fk : forall (f h : nat -> nat) n x,
  (forall y, f y = h y) -> Nat.iter n f x = Nat.iter n h x.
Proof.
  intros f h n x H. induction n as [|n IH]; [reflexivity |].
  rewrite !Nat.iter_succ, IH. apply H.
Qed.

Lemma Fk_S : forall k n, Fk (S k) n = Nat.iter n (Fk k) n.
Proof. reflexivity. Qed.

Lemma wk_0 : wk 0 = omega.
Proof. reflexivity. Qed.

Lemma wk_S : forall k, wk (S k) = osucc (wk k).
Proof. reflexivity. Qed.
