(** * Q9 abstract proof, part 1: arithmetic (no Turing machine)

    - [iter], the fast-growing hierarchy [f], [f_omega], [f_omega1] (the standard definitions, as in
      BB8/verify_m8/Defs.v, where f_omega1 is called f_w1; here [iter] is polymorphic);
    - the consumption engine [Gq k] / [Hq k] (sealed behind a Qed sigma so closed values never reduce):
        Gq 0 X     = 3X + 6
        Gq (k+1) X = (Gq k)^((3X + 6 - 2(k+1)) / 2) (Hq k)
        Hq 0 = 2,  Hq (k+1) = Gq k (Hq k)
      [Gq k X] is the size of block 0 after [X, 0^k, d+2, R] -> [Gq k X, 0^k, d, R] (Q9AbsClear.v);
    - growth facts: Gq k X >= f k X for X >= 2k, Hq (k+1) >= f_omega k, exact form Gq k X + 3 = 5 * 3^N. *)

From Coq Require Import Lia PeanoNat List.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Fixpoint iter {X : Type} (n : nat) (g : X -> X) (x : X) : X :=
  match n with
  | O => x
  | S n' => g (iter n' g x)
  end.

Lemma iter_S' : forall {X : Type} n (g : X -> X) x, iter (S n) g x = iter n g (g x).
Proof. induction n; intros; simpl. - reflexivity. - rewrite <- IHn. reflexivity. Qed.

Lemma iter_add : forall {X : Type} a b (g : X -> X) x, iter (a + b) g x = iter a g (iter b g x).
Proof. induction a; intros; simpl. - reflexivity. - rewrite IHa. reflexivity. Qed.

Lemma iter_mono_x : forall g, (forall a b, a <= b -> g a <= g b) ->
  forall n x y, x <= y -> iter n g x <= iter n g y.
Proof. intros g Hg. induction n; intros; simpl; auto. Qed.

Lemma iter_ge : forall g, (forall a, a <= g a) -> forall n x, x <= iter n g x.
Proof.
  intros g Hg. induction n; intros; simpl. - lia.
  - specialize (IHn x). specialize (Hg (iter n g x)). lia.
Qed.

Lemma iter_mono_n : forall g, (forall a, a <= g a) -> forall n m x, n <= m -> iter n g x <= iter m g x.
Proof.
  intros g Hg n m x Hnm. replace m with ((m - n) + n) by lia.
  rewrite iter_add. apply iter_ge. exact Hg.
Qed.

Lemma iter_lin : forall c g, (forall a, a + c <= g a) -> forall n x, x + c * n <= iter n g x.
Proof.
  intros c g Hg. induction n; intros x; simpl. - lia.
  - specialize (IHn x). specialize (Hg (iter n g x)). lia.
Qed.

Lemma iter_pres : forall (P : nat -> Prop) g, (forall a, P a -> P (g a)) -> forall n x, P x -> P (iter n g x).
Proof. intros P g Hg. induction n; intros; simpl; auto. Qed.

(** ** Fast-growing hierarchy (project-standard) *)

Fixpoint f (k : nat) : nat -> nat :=
  match k with
  | O => S
  | S k' => fun n => iter n (f k') n
  end.

Definition f_omega (n : nat) : nat := f n n.
Definition f_omega1 (n : nat) : nat := iter n f_omega n.

Lemma f_S : forall k n, f (S k) n = iter n (f k) n.
Proof. reflexivity. Qed.

Lemma f_props : forall k, (forall n, n <= f k n) /\ (forall a b, a <= b -> f k a <= f k b).
Proof.
  induction k as [| k [Hid Hmono]].
  - split; intros; simpl; lia.
  - split.
    + intros n. rewrite f_S. apply iter_ge. exact Hid.
    + intros a b Hab. rewrite !f_S. transitivity (iter a (f k) b).
      * apply iter_mono_x; assumption.
      * apply iter_mono_n; assumption.
Qed.

Lemma f_id : forall k n, n <= f k n.
Proof. intros. apply f_props. Qed.

Lemma f_mono : forall k a b, a <= b -> f k a <= f k b.
Proof. intros. apply f_props. assumption. Qed.

Lemma f_level : forall k n, 1 <= n -> f k n <= f (S k) n.
Proof.
  intros k n Hn. rewrite f_S. destruct n as [| n']; [lia |].
  rewrite iter_S'. apply iter_ge. apply f_id.
Qed.

Lemma f_level_mono : forall d k n, 1 <= n -> f k n <= f (d + k) n.
Proof.
  induction d; intros k n Hn. - reflexivity.
  - specialize (IHd k n Hn). pose proof (f_level (d + k) n Hn). change (S d + k) with (S (d + k)). lia.
Qed.

Lemma iter_succ_add : forall n x, iter n S x = n + x.
Proof. induction n; intros; simpl. - reflexivity. - rewrite IHn. reflexivity. Qed.

Lemma f1 : forall n, f 1 n = 2 * n.
Proof. intros. rewrite f_S. rewrite iter_succ_add. lia. Qed.

Lemma f_omega_id : forall n, n <= f_omega n.
Proof. intros n. unfold f_omega. apply f_id. Qed.

Lemma f_omega_mono : forall a b, a <= b -> f_omega a <= f_omega b.
Proof.
  intros [| a'] b Hab.
  - destruct b as [| b'].
    + reflexivity.
    + change (f_omega 0) with 1. pose proof (f_omega_id (S b')). lia.
  - unfold f_omega.
    pose proof (f_level_mono (b - S a') (S a') (S a') ltac:(lia)) as L1.
    replace (b - S a' + S a') with b in L1 by lia.
    pose proof (f_mono b (S a') b Hab). lia.
Qed.

Lemma f_omega1_mono : forall a b, a <= b -> f_omega1 a <= f_omega1 b.
Proof.
  intros a b Hab. unfold f_omega1.
  transitivity (iter a f_omega b).
  - apply iter_mono_x; [apply f_omega_mono | exact Hab].
  - apply iter_mono_n; [apply f_omega_id | exact Hab].
Qed.

(** ** The sealed engine Gq / Hq *)

Fixpoint GH (i : nat) : (nat -> nat) * nat :=
  match i with
  | O => (fun X => 3 * X + 6, 2)
  | S i' => let p := GH i' in
            ((fun X => iter ((3 * X + 6 - 2 * S i') / 2) (fst p) (snd p)), fst p (snd p))
  end.

Definition GHspec (g : nat -> nat -> nat) (h : nat -> nat) : Prop :=
  (forall X, g 0 X = 3 * X + 6) /\ h 0 = 2 /\
  (forall i X, g (S i) X = iter ((3 * X + 6 - 2 * S i) / 2) (g i) (h i)) /\
  (forall i, h (S i) = g i (h i)).

Lemma GH_sig : { gh : (nat -> nat -> nat) * (nat -> nat) | GHspec (fst gh) (snd gh) }.
Proof.
  exists ((fun i => fst (GH i)), (fun i => snd (GH i))).
  unfold GHspec; simpl. repeat split; reflexivity.
Qed.

Definition Gq : nat -> nat -> nat := fst (proj1_sig GH_sig).
Definition Hq : nat -> nat := snd (proj1_sig GH_sig).

Lemma Gq_0 : forall X, Gq 0 X = 3 * X + 6.
Proof. unfold Gq. destruct (proj2_sig GH_sig) as [E _]. exact E. Qed.

Lemma Hq_0 : Hq 0 = 2.
Proof. unfold Hq. destruct (proj2_sig GH_sig) as [_ [E _]]. exact E. Qed.

Lemma Gq_S : forall i X, Gq (S i) X = iter ((3 * X + 6 - 2 * S i) / 2) (Gq i) (Hq i).
Proof. unfold Gq, Hq. destruct (proj2_sig GH_sig) as [_ [_ [E _]]]. exact E. Qed.

Lemma Hq_S : forall i, Hq (S i) = Gq i (Hq i).
Proof. unfold Gq, Hq. destruct (proj2_sig GH_sig) as [_ [_ [_ E]]]. exact E. Qed.

Global Opaque Gq Hq.

(** division facts for lia *)
Lemma div2_spec : forall a, 2 * (a / 2) <= a /\ a < 2 * (a / 2) + 2.
Proof. intros a. pose proof (Nat.div_mod a 2 ltac:(lia)). pose proof (Nat.mod_upper_bound a 2 ltac:(lia)). lia. Qed.

Lemma GH_lin : forall k, (forall y, y + 6 <= Gq k y) /\ 6 * k + 2 <= Hq k.
Proof.
  induction k as [| k [IG IH]].
  - split. + intros y. rewrite Gq_0. lia. + rewrite Hq_0. lia.
  - split.
    + intros y. rewrite Gq_S.
      pose proof (iter_lin 6 (Gq k) IG ((3 * y + 6 - 2 * S k) / 2) (Hq k)).
      pose proof (div2_spec (3 * y + 6 - 2 * S k)). lia.
    + rewrite Hq_S. specialize (IG (Hq k)). lia.
Qed.

Lemma Gq_ge6 : forall k y, y + 6 <= Gq k y.
Proof. intros. apply GH_lin. Qed.

Lemma Gq_id : forall k y, y <= Gq k y.
Proof. intros. pose proof (Gq_ge6 k y). lia. Qed.

Lemma Hq_ge : forall k, 6 * k + 2 <= Hq k.
Proof. intros. apply GH_lin. Qed.

Lemma Gq_ge_k2 : forall k y, k + 2 <= Gq k y.
Proof.
  intros [| k] y.
  - rewrite Gq_0. lia.
  - rewrite Gq_S. pose proof (iter_lin 6 (Gq k) (Gq_ge6 k) ((3 * y + 6 - 2 * S k) / 2) (Hq k)).
    pose proof (div2_spec (3 * y + 6 - 2 * S k)). pose proof (Hq_ge k).
    destruct k; [rewrite Hq_0 in *|]; lia.
Qed.

Lemma Gq_even_all : forall k, (forall y, Nat.Even y -> Nat.Even (Gq k y)) /\ Nat.Even (Hq k).
Proof.
  induction k as [| k [IG IH]].
  - split.
    + intros y [a ->]. rewrite Gq_0. exists (3 * a + 3). lia.
    + rewrite Hq_0. exists 1. lia.
  - split.
    + intros y _. rewrite Gq_S. apply iter_pres; assumption.
    + rewrite Hq_S. apply IG, IH.
Qed.

Lemma Gq_even : forall k y, Nat.Even y -> Nat.Even (Gq k y).
Proof. intros. apply Gq_even_all. assumption. Qed.

Lemma Gq_even_S : forall k y, Nat.Even (Gq (S k) y).
Proof. intros. rewrite Gq_S. apply iter_pres; [apply Gq_even | apply Gq_even_all]. Qed.

Lemma Gq_mono : forall k a b, a <= b -> Gq k a <= Gq k b.
Proof.
  intros [| k] a b Hab.
  - rewrite !Gq_0. lia.
  - rewrite !Gq_S. apply iter_mono_n; [apply Gq_id |].
    apply Nat.Div0.div_le_mono; lia.
Qed.

Lemma Gq_ge_H : forall k y, 1 <= k -> k <= y -> Hq k <= Gq k y.
Proof.
  intros [| k] y Hk Hy; [lia |].
  rewrite Gq_S, Hq_S. pose proof (div2_spec (3 * y + 6 - 2 * S k)).
  pose proof (iter_mono_n (Gq k) (Gq_id k) 1 ((3 * y + 6 - 2 * S k) / 2) (Hq k) ltac:(lia)).
  simpl in H0. exact H0.
Qed.

(** Gq dominates f on 2k <= X *)

Lemma iter_G_f : forall k, (forall X, 2 * k <= X -> f k X <= Gq k X) ->
  forall n w X, 2 * k <= X -> X <= w -> iter n (f k) X <= iter n (Gq k) w.
Proof.
  intros k Hk. induction n; intros w X HX Hw; simpl. - exact Hw.
  - specialize (IHn w X HX Hw).
    pose proof (iter_ge (Gq k) (Gq_id k) n w).
    pose proof (f_mono k _ _ IHn).
    pose proof (Hk (iter n (Gq k) w) ltac:(lia)). lia.
Qed.

(** Gq (S k) Z = Gq k v with a large v *)
Lemma Gq_split_gen : forall k, (forall X, 2 * k <= X -> f k X <= Gq k X) ->
  forall Z, 2 * S k <= Z -> exists v, Gq (S k) Z = Gq k v /\ f (S k) Z <= v.
Proof.
  intros k Hk Z HZ. rewrite Gq_S.
  set (t := (3 * Z + 6 - 2 * S k) / 2).
  pose proof (div2_spec (3 * Z + 6 - 2 * S k)) as Ht. fold t in Ht.
  set (s := t - 1 - Z).
  assert (Et : t = S (Z + s)) by lia.
  rewrite Et. simpl.
  exists (iter (Z + s) (Gq k) (Hq k)). split; [reflexivity |].
  rewrite iter_add. rewrite ?f_S.
  apply iter_G_f; [exact Hk | lia |].
  pose proof (iter_lin 6 (Gq k) (Gq_ge6 k) s (Hq k)). pose proof (Hq_ge k). lia.
Qed.

Lemma G_f : forall k X, 2 * k <= X -> f k X <= Gq k X.
Proof.
  induction k; intros X HX.
  - simpl. rewrite Gq_0. lia.
  - destruct (Gq_split_gen k IHk X HX) as [v [E Hv]]. rewrite E.
    pose proof (Gq_id k v). lia.
Qed.

Lemma Gq_split : forall k Z, 2 * S k <= Z -> exists v, Gq (S k) Z = Gq k v /\ f (S k) Z <= v.
Proof. intros. apply Gq_split_gen; [apply G_f | assumption]. Qed.

Lemma H_f : forall k, f_omega k <= Hq (S k).
Proof.
  intros k. unfold f_omega. rewrite Hq_S. pose proof (Hq_ge k).
  pose proof (G_f k (Hq k) ltac:(lia)). pose proof (f_mono k k (Hq k) ltac:(lia)). lia.
Qed.

(** Gq (k+1) y for y >= k+1 is >= f_omega k *)
Lemma Gq_ge_fw : forall k y, S k <= y -> f_omega k <= Gq (S k) y.
Proof.
  intros k y Hy. pose proof (H_f k). pose proof (Gq_ge_H (S k) y ltac:(lia) Hy). lia.
Qed.

(** exact form Gq k y + 3 = 5 * 3^N *)
Lemma iter_G0 : forall t x, iter t (Gq 0) x + 3 = 3 ^ t * (x + 3).
Proof.
  induction t; intros x; simpl. - lia.
  - rewrite Gq_0. specialize (IHt x). nia.
Qed.

Lemma G_form : forall k y, 1 <= k -> k <= y -> exists N, Gq k y + 3 = 5 * 3 ^ N /\ y <= N.
Proof.
  induction k as [| k IHk]; intros y Hk Hy; [lia |].
  rewrite Gq_S. pose proof (div2_spec (3 * y + 6 - 2 * S k)) as Ht.
  set (t := (3 * y + 6 - 2 * S k) / 2) in *.
  destruct k as [| k'].
  - exists t. rewrite iter_G0, Hq_0. split; lia.
  - assert (Et : t = S (t - 1)) by lia. rewrite Et. simpl.
    set (z := iter (t - 1) (Gq (S k')) (Hq (S k'))).
    pose proof (iter_lin 6 (Gq (S k')) (Gq_ge6 (S k')) (t - 1) (Hq (S k'))). fold z in H.
    pose proof (Hq_ge (S k')).
    destruct (IHk z ltac:(lia) ltac:(lia)) as [N [EN HN]].
    exists N. split; [exact EN | lia].
Qed.

Lemma pow3_odd : forall N, exists b, 3 ^ N = 2 * b + 1.
Proof.
  induction N as [| N [b Hb]]. - exists 0. reflexivity.
  - exists (3 * b + 1). rewrite Nat.pow_succ_r'. lia.
Qed.

(** Every 5 * 3^N - 3 is even *)
Lemma form_even : forall Y N, Y + 3 = 5 * 3 ^ N -> Nat.Even Y.
Proof.
  intros Y N E. destruct (pow3_odd N) as [b Hb]. exists (5 * b + 1). lia.
Qed.
