(** * Q9 TM-level vocabulary: crossings and the small phases every block rule is built from *)

From Q9 Require Import Q9Defs.
From BB8 Require Import Individual92.
From Coq Require Import Lia PeanoNat List.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Tape normalization (as in BB9_champ20_3round.v) *)

Lemma align_lpow : forall (x : Sym) xs ys n,
  (x::xs)^^n *> x >> ys = x >> (xs ++ [x])^^n *> ys.
Proof.
  induction n.
  - reflexivity.
  - simpl. repeat rewrite Str_app_assoc. rewrite IHn. reflexivity.
Qed.

Lemma align_lpow_const : forall (x : Sym) xs n,
  (x::xs)^^n *> const x = x >> (xs ++ [x])^^n *> const x.
Proof. intros. rewrite const_unfold at 1. apply align_lpow. Qed.

Ltac align_tape := repeat ((rewrite align_lpow || rewrite align_lpow_const); simpl app).
Ltac norm_nat := repeat progress (rewrite ?Nat.add_succ_r, ?Nat.add_0_r; simpl).

Lemma lpow_merge : forall (xs : list Sym) n m Y, xs^^n *> xs^^m *> Y = xs^^(n + m) *> Y.
Proof. intros. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

Lemma zero_const : (0 >> const 0 : side) = const 0.
Proof. symmetry. apply const_unfold. Qed.

Ltac finish_norm := apply evstep_refl'; norm_nat; align_tape; repeat rewrite lpow_merge; repeat rewrite zero_const;
  try reflexivity; lia_refl.

(** Run until the target is reached up to tape normalization. *)
Ltac run := repeat (try solve [finish_norm]; step).

(** ** Crossings *)

Lemma cr_AR : forall n l r, l {{A}}> [1]^^n *> r -->* [1]^^n *> l {{A}}> r.
Proof. induction n; intros. - finish. - execute. follow IHn. finish_norm. Qed.

Lemma cr_EL : forall n l r, [1]^^n *> l <{{E}} r -->* l <{{E}} [1]^^n *> r.
Proof. induction n; intros. - finish. - execute. follow IHn. finish_norm. Qed.

Lemma cr_FL : forall n l r, [1]^^n *> l <{{F}} r -->* l <{{F}} [1]^^n *> r.
Proof. induction n; intros. - finish. - execute. follow IHn. finish_norm. Qed.

(** ** L1: one tripling round, and the full tripling loop *)

Lemma L1_step : forall n r,
  [1]^^n *> const 0 {{A}}> 0 >> 0 >> 1 >> r -->+ [1]^^(n + 3) *> const 0 {{A}}> 0 >> 0 >> r.
Proof.
  intros. eapply progress_intro; [prove_step | simpl_tape]. execute.
  follow cr_EL. execute. follow cr_AR. run.
Qed.

Lemma L1 : forall m n r,
  [1]^^n *> const 0 {{A}}> 0 >> 0 >> [1]^^m *> r -->* [1]^^(n + 3 * m) *> const 0 {{A}}> 0 >> 0 >> r.
Proof.
  induction m; intros.
  - finish.
  - simpl lpow. simpl Str_app. eapply evstep_trans; [apply progress_evstep; apply L1_step |].
    follow IHm. finish.
Qed.

(** ** PASS: the head walks one cell right across a zero gap, turning the left block into (10) pairs *)

Lemma PASS1 : forall M l r,
  [1]^^(S M) *> 0 >> l {{A}}> 0 >> 0 >> 0 >> r -->+ [1]^^M *> 0 >> 0 >> 1 >> l {{A}}> 0 >> 0 >> r.
Proof.
  intros. eapply progress_intro; [prove_step | simpl_tape]. execute.
  follow cr_FL. align_tape. execute. follow cr_AR. run.
Qed.

(** Generic driver: step, cross runs of 1s, re-align a power when the head is stuck on it. *)
Ltac go_cr := first [follow cr_AR | follow cr_EL | follow cr_FL].
Ltac go := repeat (try solve [finish_norm]; first [step | go_cr | (align_tape; step)]).
Ltac gop := intros; eapply progress_intro; [prove_step | simpl_tape]; go.

Lemma PASSn : forall k M l r,
  [1]^^(k + M) *> 0 >> l {{A}}> 0 >> 0 >> [0]^^k *> r -->* [1]^^M *> 0 >> [0;1]^^k *> l {{A}}> 0 >> 0 >> r.
Proof.
  induction k; intros.
  - finish.
  - simpl Nat.add. simpl lpow at 2. simpl Str_app at 2.
    eapply evstep_trans; [apply progress_evstep; apply PASS1 |].
    follow IHk. finish_norm.
Qed.

(** ** P3a / P3b: the head reaches a block (D reads a 1) *)

Lemma P3a : forall N k l r,
  [1]^^N *> 0 >> [0;1]^^(S k) *> l {{A}}> 0 >> 0 >> 1 >> r -->+ [1]^^(N + 4) *> [0;1]^^k *> l {{A}}> 0 >> 0 >> r.
Proof. gop. Qed.

Lemma P3b : forall N l r,
  [1]^^N *> 0 >> l {{A}}> 0 >> 0 >> 1 >> r -->+ 0 >> l <{{E}} [1]^^(S N) *> 0 >> 0 >> r.
Proof. gop. Qed.

(** ** P4: E turns two (10) pairs into a 2-block *)

Lemma P4 : forall l r, 0 >> 1 >> 0 >> 1 >> l <{{E}} r -->+ l <{{E}} 1 >> 1 >> 0 >> 0 >> r.
Proof. gop. Qed.

Lemma P5 : forall r, 0 >> 1 >> const 0 <{{E}} r -->+ [1]^^3 *> const 0 {{A}}> 0 >> 0 >> r.
Proof. gop. Qed.

Lemma P5x : forall l r, 0 >> 1 >> 1 >> 0 >> l <{{E}} 1 >> 1 >> r -->+ [1]^^2 *> 0 >> l {{A}}> 0 >> 0 >> 1 >> r.
Proof. gop. Qed.

Lemma P5xc : forall r, 0 >> 1 >> 1 >> const 0 <{{E}} 1 >> 1 >> r -->+ [1]^^2 *> const 0 {{A}}> 0 >> 0 >> 1 >> r.
Proof. intros. rewrite <- zero_const. apply P5x. Qed.

Lemma P6 : forall r, const 0 <{{E}} 1 >> 1 >> 0 >> 0 >> r -->+ [1]^^4 *> const 0 {{A}}> 0 >> 0 >> r.
Proof. gop. Qed.

Lemma PE : forall l r, 0 >> l {{A}}> 0 >> 0 >> 0 >> r -->+ l <{{E}} 1 >> 0 >> 0 >> 0 >> r.
Proof. gop. Qed.

Lemma HALTE : forall r,
  0 >> 1 >> 1 >> 1 >> const 0 <{{E}} 1 >> 1 >> 0 >> 0 >> r -->+ (0 >> 0 >> 1 >> const 0) {{I}}> 1 >> 0 >> 0 >> 1 >> 0 >> 0 >> r.
Proof. gop. Qed.

Lemma P4n : forall j l r, [0;1;0;1]^^j *> l <{{E}} r -->* l <{{E}} [1;1;0;0]^^j *> r.
Proof.
  induction j; intros.
  - finish.
  - simpl lpow. simpl Str_app. eapply evstep_trans; [apply progress_evstep; apply P4 |].
    follow IHj. finish_norm.
Qed.

(** ** Tape conversions *)

Lemma pow1_S2 : forall d (s : side), [1]^^(d + 2) *> s = 1 >> 1 >> [1]^^d *> s.
Proof. intros. replace (d + 2) with (S (S d)) by lia. reflexivity. Qed.

Lemma zz : forall i (s : side), [0;0]^^i *> 0 >> 0 >> s = [0]^^(2 * i + 2) *> s.
Proof.
  induction i; intros.
  - reflexivity.
  - replace (2 * S i + 2) with (S (S (2 * i + 2))) by lia.
    cbn [lpow app Str_app]. rewrite IHi. reflexivity.
Qed.

Lemma p01_2 : forall i (s : side), [0;1]^^(2 * i) *> s = [0;1;0;1]^^i *> s.
Proof.
  induction i; intros.
  - reflexivity.
  - replace (2 * S i) with (S (S (2 * i))) by lia. cbn [lpow app Str_app]. rewrite IHi. reflexivity.
Qed.

Lemma p01_S : forall k (s : side), [0;1]^^(S k) *> s = [0;1]^^k *> 0 >> 1 >> s.
Proof. intros. change (0 >> 1 >> s) with ([0;1] *> s). rewrite lpow_shift'. reflexivity. Qed.

Lemma rb_zeros : forall i L, rblocks (repeat 0%nat i ++ L) = [0;0]^^i *> rblocks L.
Proof. induction i; intros. - reflexivity. - simpl. rewrite IHi. reflexivity. Qed.

Lemma rb_twos : forall i L, rblocks (repeat 2%nat i ++ L) = [0;0;1;1]^^i *> rblocks L.
Proof. induction i; intros. - reflexivity. - simpl. rewrite IHi. reflexivity. Qed.

Lemma blk_cons : forall x L, blk (x :: L) = [1]^^3 *> const 0 {{A}}> 0 >> 0 >> [1]^^x *> rblocks L.
Proof. reflexivity. Qed.

Lemma twos_shift : forall i (X : side),
  1 >> 1 >> [0;0;1;1]^^i *> 0 >> 0 >> X = [1;1;0;0]^^(S i) *> X.
Proof.
  induction i; intros.
  - reflexivity.
  - cbn [lpow app Str_app]. rewrite IHi. reflexivity.
Qed.

Lemma blk_twos : forall i V L,
  blk (repeat 2%nat i ++ V :: L) = [1]^^3 *> const 0 {{A}}> 0 >> 0 >> [1;1;0;0]^^i *> [1]^^V *> rblocks L.
Proof.
  intros. destruct i.
  - reflexivity.
  - simpl repeat. simpl app. rewrite blk_cons. rewrite rb_twos. simpl rblocks.
    rewrite <- twos_shift. reflexivity.
Qed.

(** Forward-chaining helper for rule proofs. *)
Ltac fw H := lazymatch goal with
  | |- _ -->+ _ => first [eapply progress_evstep_trans; [apply H |] | eapply evstep_progress_trans; [apply H |]]
  | |- _ -->* _ => eapply evstep_trans; [first [apply H | apply progress_evstep; apply H] |]
  end.
Ltac fin H := first [apply H | apply progress_evstep; apply H].

Lemma p01_cons : forall k (s : side), [0;1]^^(S k) *> s = 0 >> 1 >> [0;1]^^k *> s.
Proof. reflexivity. Qed.

Lemma p01_E : forall i (s : side), 0 >> 1 >> [0;1]^^(2 * i) *> s = [0;1;0;1]^^i *> 0 >> 1 >> s.
Proof. intros. change (0 >> 1 >> [0;1]^^(2 * i) *> s) with ([0;1]^^(S (2 * i)) *> s). rewrite p01_S, p01_2. reflexivity. Qed.

(** ** R0 tail: from the end of the tripling loop to the next block moment *)

Lemma R0T : forall i n d r, 2 * i + 2 <= n ->
  [1]^^n *> const 0 {{A}}> 0 >> 0 >> [0;0]^^i *> 0 >> 0 >> [1]^^(d + 2) *> r -->+
  [1]^^3 *> const 0 {{A}}> 0 >> 0 >> [1;1;0;0]^^i *> [1]^^(n + 3 - 2 * i) *> 0 >> 0 >> [1]^^d *> r.
Proof.
  intros i n d r H. rewrite zz, pow1_S2.
  replace ([1]^^n *> const 0) with ([1]^^(2 * i + 2 + (n - (2 * i + 2))) *> 0 >> const 0)
    by (rewrite zero_const; do 2 f_equal; lia).
  replace (n + 3 - 2 * i) with (S (n - (2 * i + 2) + 4)) by lia.
  generalize (n - (2 * i + 2)) as M. intros M. clear H.
  fw PASSn.
  replace (2 * i + 2) with (S (S (2 * i))) by lia.
  fw P3a. rewrite p01_cons. fw P3b. rewrite p01_E. fw P4n. fin P5.
Qed.

(** ** MID: from the E moment after P4 to the 4-left moment (used by R2, K2, R3, T) *)

Lemma MID : forall k r,
  0 >> 1 >> 1 >> [0;1;0;1]^^(S k) *> const 0 <{{E}} 1 >> 1 >> r -->+
  [1]^^4 *> const 0 {{A}}> 0 >> 0 >> [1;1;0;0]^^k *> [1]^^3 *> 0 >> 0 >> r.
Proof.
  intros. fw (P5x (1 >> 0 >> 1 >> [0;1;0;1]^^k *> const 0)).
  fw (P3b 2 (1 >> 0 >> 1 >> [0;1;0;1]^^k *> const 0)).
  fw (P4n (S k) (const 0)). fin P6.
Qed.

(** ** Tails after MID *)

Lemma TL : forall r,
  [1]^^4 *> const 0 {{A}}> 0 >> 0 >> 1 >> 1 >> 0 >> 0 >> 1 >> 1 >> r -->+
  [1]^^3 *> const 0 {{A}}> 0 >> 0 >> [1]^^13 *> 0 >> 0 >> r.
Proof.
  intros. fw (L1 2 4 (0 >> 0 >> 1 >> 1 >> r)).
  fin (R0T 0 10 0 r ltac:(lia)).
Qed.

Lemma TLR2 : forall V r,
  [1]^^4 *> const 0 {{A}}> 0 >> 0 >> 1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 0 >> [1]^^(V + 2) *> r -->+
  [1]^^3 *> const 0 {{A}}> 0 >> 0 >> 1 >> 1 >> 0 >> 0 >> [1]^^14 *> 0 >> 0 >> [1]^^V *> r.
Proof.
  intros. fw (L1 3 4 (0 >> 0 >> 0 >> 0 >> [1]^^(V + 2) *> r)).
  fin (R0T 1 13 V r ltac:(lia)).
Qed.

(** ** HC: common head of R2, K2, R3 *)

Lemma HC : forall k x d R, 2 * k + 1 <= 3 * x ->
  blk (x :: repeat 0%nat (S k) ++ 1%nat :: 0%nat :: (d + 2) :: R) -->+
  [1]^^4 *> const 0 {{A}}> 0 >> 0 >> [1;1;0;0]^^k *> [1]^^3 *> 0 >> 0 >> 0 >> 0 >>
    [1]^^(3 * x + 4 - 2 * k) *> 0 >> 0 >> [1]^^d *> rblocks R.
Proof.
  intros k x d R H.
  rewrite blk_cons, rb_zeros. cbn [rblocks]. rewrite zz.
  replace (3 * x + 4 - 2 * k) with (S (3 * x - 1 - 2 * k + 4)) by lia.
  fw (L1 x 3).
  replace ([1]^^(3 + 3 * x) *> const 0) with ([1]^^(2 * S k + 2 + (3 * x - 1 - 2 * k)) *> 0 >> const 0)
    by (rewrite zero_const; do 2 f_equal; lia).
  generalize (3 * x - 1 - 2 * k) as M. intros M. clear H.
  fw (PASSn (2 * S k + 2) M (const 0)).
  replace (2 * S k + 2) with (S (S (2 * k + 2))) by lia.
  fw (P3a M (S (2 * k + 2))).
  rewrite p01_cons.
  replace (M + 4) with (4 + M) by lia.
  fw (PASSn 4 M (1 >> [0;1]^^(2 * k + 2) *> const 0)).
  rewrite pow1_S2.
  fw (P3a M 3).
  rewrite p01_cons.
  fw P3b.
  replace (2 * k + 2) with (2 * S k) by lia. rewrite p01_2.
  fw (P4 (0 >> 1 >> 1 >> [0;1;0;1]^^(S k) *> const 0)).
  replace (4 + M) with (M + 4) by lia.
  fin MID.
Qed.

Lemma sh0011 : forall j (s : side), 0 >> 0 >> [1;1;0;0]^^j *> s = [0;0;1;1]^^j *> 0 >> 0 >> s.
Proof.
  induction j; intros.
  - reflexivity.
  - cbn [lpow app Str_app]. rewrite IHj. reflexivity.
Qed.

(** ** Passes over the blank right end (rule T) *)

Lemma const_zeros : forall n, [0]^^n *> const 0 = const 0.
Proof. induction n. - reflexivity. - simpl. rewrite IHn. apply zero_const. Qed.

Lemma PASSc : forall N l,
  [1]^^N *> 0 >> l {{A}}> 0 >> 0 >> const 0 -->* 0 >> [0;1]^^N *> l {{A}}> 0 >> 0 >> const 0.
Proof.
  intros. pose proof (PASSn N 0 l (const 0)) as H.
  rewrite const_zeros, Nat.add_0_r in H. exact H.
Qed.

Lemma PEc : forall l, 0 >> l {{A}}> 0 >> 0 >> const 0 -->+ l <{{E}} 1 >> const 0.
Proof. gop. Qed.
