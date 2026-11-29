(** * KFun.v : the numbers of K1's run.

    g0 w = 2w + 4,   G 0 w = g0^(w+2)(0),   G (K+1) w = (G K)^(w+2)(0).
    G is sealed behind a Qed-opaque existence proof: its closed values are astronomically large and must
    never be unfolded by the unifier or the kernel. *)
From Coq Require Import Lia PeanoNat.
From BB7 Require Import Defs.   (* iter *)
Local Open Scope nat_scope.

Lemma iter_S_r : forall n g x, iter (S n) g x = iter n g (g x).
Proof. induction n; intros; simpl in *; [reflexivity | rewrite <- IHn; reflexivity]. Qed.

Lemma iter_add : forall a b g x, iter (a + b) g x = iter a g (iter b g x).
Proof. induction a; intros; simpl; [reflexivity | rewrite IHa; reflexivity]. Qed.

Definition g0 (w : nat) : nat := 4 + 2 * w.

Fixpoint Gf (K : nat) : nat -> nat :=
  match K with
  | O => fun w => iter (w + 2) g0 0
  | S K' => fun w => iter (w + 2) (Gf K') 0
  end.

Definition G_spec (G : nat -> nat -> nat) : Prop :=
  (forall w, G 0 w = iter (w + 2) g0 0) /\ (forall K w, G (S K) w = iter (w + 2) (G K) 0).

Lemma G_exists : { G : nat -> nat -> nat | G_spec G }.
Proof. exists Gf. split; intros; reflexivity. Qed.

Definition G : nat -> nat -> nat := proj1_sig G_exists.

Lemma G_0 : forall w, G 0 w = iter (w + 2) g0 0.
Proof. exact (proj1 (proj2_sig G_exists)). Qed.

Lemma G_S : forall K w, G (S K) w = iter (w + 2) (G K) 0.
Proof. exact (proj2 (proj2_sig G_exists)). Qed.

(** The step function of a weight-K item: weight 0 doubles (g0), weight K+1 applies G K. *)
Definition stepf (K : nat) : nat -> nat :=
  match K with
  | O => g0
  | S K' => G K'
  end.

Definition Ov (K m w : nat) : nat := iter m (stepf K) w.

Lemma G_0_eq : forall w, G 0 w = g0 (Ov 0 (S w) 0).
Proof. intros. rewrite G_0. replace (w + 2) with (S (S w)) by lia. reflexivity. Qed.

Lemma G_S_eq : forall K w, G (S K) w = G K (Ov (S K) (S w) 0).
Proof. intros. rewrite G_S. replace (w + 2) with (S (S w)) by lia. reflexivity. Qed.

Lemma G_pos : forall K w, 1 <= G K w.
Proof.
  induction K; intros.
  - rewrite G_0_eq. unfold g0. lia.
  - rewrite G_S_eq. apply IHK.
Qed.

Lemma O_pos : forall K m w, 1 <= w \/ 1 <= m -> 1 <= Ov K m w.
Proof.
  intros K m w H. destruct m.
  - unfold Ov. simpl. lia.
  - unfold Ov. simpl. destruct K; simpl.
    + unfold g0. lia.
    + apply G_pos.
Qed.

(** ** The numbers of the natural run (see KRun.v) *)
Definition W0 : nat := G 1 (Ov 2 1 0).
Definition A1 : nat := 2 * (W0 - 1).
Definition W1 : nat := G A1 (Ov (S A1) 3 0).
Definition A2 : nat := 2 * (W1 - 1).
Definition Xh : nat := Ov (S A2) (W0 + 2) 0.

(** The score (KMain.v: every halting configuration reached from the blank tape has sigmaK1 ones). *)
Definition sigmaK1 : nat := 28 + 8 * Xh + 2 * A2.
