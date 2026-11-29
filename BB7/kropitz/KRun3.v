(** * KRun3.v : the recursion of K1's run (items, chains, rounds) on the list configurations of KAbs3.v.

    Lconf w j t : the last item is -1 (w = 0) or 2w - 1 (w >= 1), with a separator of weight j to its left;
    t = the rest of the list (item, weight of its left separator), nearest first; the sentinel is the last weight.
    STEP K : an item y+4 whose right separator has weight K becomes y, and w becomes stepf K w
             (weight 0: g0 w = 2w+4; weight K+1: G K w, through a whole chain of weight K).
    CHAIN K: a fresh pair (item 4w+7, weight K, item -1) collapses into the value G K w, and the separator to
             its left gains K+1. *)
From BB7 Require Import Individual72.
From BB7 Require Import KDefs3 K3_base KAbs3 KFun.
From Coq Require Import Lia PeanoNat List.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Definition Lconf (w j : nat) (t : list (nat * nat)) : Q * tape :=
  match w with
  | 0 => Aneg j t
  | S w' => Aconf (((1 + 2 * w')%nat, (j)%nat) :: t)
  end.

Lemma PQ0w : forall w v k t, Lconf w 0 (((5 + v)%nat, (k)%nat) :: t) -->* Lconf (g0 w) 0 (((1 + v)%nat, (k)%nat) :: t).
Proof.
  intros [| w] v k t.
  - exact (PQc_A v k t).
  - unfold g0. replace (4 + 2 * S w) with (S (5 + 2 * w)) by lia. cbn [Lconf].
    replace (1 + 2 * (5 + 2 * w)) with (11 + 2 * (2 * w)) by lia.
    exact (PQa_A (2 * w) v k t).
Qed.

Lemma PQ1w : forall w K v k t,
  Lconf w (S K) (((5 + v)%nat, (k)%nat) :: t) -->* Lconf 0 K (((7 + 4 * w)%nat, (0)%nat) :: ((1 + v)%nat, (k)%nat) :: t).
Proof.
  intros [| w] K v k t.
  - exact (PQd_A K v k t).
  - cbn [Lconf]. replace (7 + 4 * S w) with (11 + 2 * (2 * w)) by lia.
    exact (PQb_A (2 * w) K v k t).
Qed.

Lemma C0w : forall w i t, Lconf w 0 (((3)%nat, (i)%nat) :: t) -->* Lconf (g0 w) (S i) t.
Proof.
  intros [| w] i t.
  - exact (Cc_A i t).
  - unfold g0. replace (4 + 2 * S w) with (S (5 + 2 * w)) by lia. cbn [Lconf].
    replace (1 + 2 * (5 + 2 * w)) with (11 + 2 * (2 * w)) by lia.
    exact (Ca_A (2 * w) i t).
Qed.

Lemma C1w : forall w K i t, Lconf w (S K) (((3)%nat, (i)%nat) :: t) -->* Lconf 0 K (((7 + 4 * w)%nat, (S i)%nat) :: t).
Proof.
  intros [| w] K i t.
  - exact (Cd_A K i t).
  - cbn [Lconf]. replace (7 + 4 * S w) with (11 + 2 * (2 * w)) by lia.
    exact (Cb_A (2 * w) K i t).
Qed.

Lemma RBw : forall w h, Lconf (S w) h [] -->* Lconf 0 (1 + 2 * w) [((9 + 2 * h)%nat, (0)%nat)].
Proof. intros. exact (RB_A (2 * w) h). Qed.

Lemma Hw : forall w J i t, Lconf (S w) (S J) (((1)%nat, (i)%nat) :: t) -->* Hcfg (2 * w) J i t.
Proof. intros. exact (Hb_A (2 * w) J i t). Qed.

(** ** Items and chains *)
Lemma OUT_of_STEP : forall K,
  (forall w v k t, Lconf w K (((5 + v)%nat, (k)%nat) :: t) -->* Lconf (stepf K w) K (((1 + v)%nat, (k)%nat) :: t)) ->
  forall b m w s t, 1 <= b -> Lconf w K (((b + 4 * m)%nat, (s)%nat) :: t) -->* Lconf (Ov K m w) K (((b)%nat, (s)%nat) :: t).
Proof.
  intros K HS b m. induction m; intros w s t Hb.
  - rewrite Nat.add_0_r. apply evstep_refl'. reflexivity.
  - replace (b + 4 * S m) with (5 + (b - 1 + 4 * m)) by lia.
    eapply evstep_trans; [apply HS |].
    replace (1 + (b - 1 + 4 * m)) with (b + 4 * m) by lia.
    unfold Ov. rewrite iter_S_r. apply IHm. exact Hb.
Qed.

Lemma STEP_CHAIN : forall K,
  (forall w v k t, Lconf w K (((5 + v)%nat, (k)%nat) :: t) -->* Lconf (stepf K w) K (((1 + v)%nat, (k)%nat) :: t)) /\
  (forall w s t, Lconf 0 K (((7 + 4 * w)%nat, (s)%nat) :: t) -->* Lconf (G K w) (s + S K) t).
Proof.
  induction K as [| K [HS HC]].
  - assert (S0 : forall w v k t, Lconf w 0 (((5 + v)%nat, (k)%nat) :: t) -->* Lconf (stepf 0 w) 0 (((1 + v)%nat, (k)%nat) :: t))
      by exact PQ0w.
    split; [exact S0 |].
    intros w s t.
    replace (7 + 4 * w) with (3 + 4 * S w) by lia.
    eapply evstep_trans; [apply (OUT_of_STEP 0 S0 3 (S w) 0 s t); lia |].
    eapply evstep_trans; [apply C0w |].
    rewrite G_0_eq. replace (s + 1) with (S s) by lia. apply evstep_refl'. reflexivity.
  - assert (S1 : forall w v k t, Lconf w (S K) (((5 + v)%nat, (k)%nat) :: t) -->* Lconf (stepf (S K) w) (S K) (((1 + v)%nat, (k)%nat) :: t)).
    { intros w v k t.
      eapply evstep_trans; [apply PQ1w |].
      exact (HC w 0 (((1 + v)%nat, (k)%nat) :: t)). }
    split; [exact S1 |].
    intros w s t.
    replace (7 + 4 * w) with (3 + 4 * S w) by lia.
    eapply evstep_trans; [apply (OUT_of_STEP (S K) S1 3 (S w) 0 s t); lia |].
    eapply evstep_trans; [apply C1w |].
    eapply evstep_trans; [apply HC |].
    rewrite G_S_eq. replace (S s + S K) with (s + S (S K)) by lia. apply evstep_refl'. reflexivity.
Qed.

Lemma OUT : forall K b m w s t, 1 <= b -> Lconf w K (((b + 4 * m)%nat, (s)%nat) :: t) -->* Lconf (Ov K m w) K (((b)%nat, (s)%nat) :: t).
Proof. intros K. apply OUT_of_STEP. apply (STEP_CHAIN K). Qed.

Lemma CHAIN : forall K w s t, Lconf 0 K (((7 + 4 * w)%nat, (s)%nat) :: t) -->* Lconf (G K w) (s + S K) t.
Proof. intros K. apply (STEP_CHAIN K). Qed.

(** ** Rounds: a top item 3+4m (weight A+1) ends in a rebuild; a top item 1+4m halts. *)
Lemma ROUND : forall A m,
  Lconf 0 (S A) [((3 + 4 * m)%nat, (0)%nat)] -->* Lconf 0 (1 + 2 * (G A (Ov (S A) m 0) - 1)) [((13 + 2 * A)%nat, (0)%nat)].
Proof.
  intros.
  eapply evstep_trans; [apply (OUT (S A) 3 m 0 0 []); lia |].
  eapply evstep_trans; [apply C1w |].
  eapply evstep_trans; [apply CHAIN |].
  pose proof (G_pos A (Ov (S A) m 0)) as HG.
  replace (G A (Ov (S A) m 0)) with (S (G A (Ov (S A) m 0) - 1)) at 1 by lia.
  eapply evstep_trans; [apply RBw |].
  replace (9 + 2 * (1 + S A)) with (13 + 2 * A) by lia.
  apply evstep_refl'. reflexivity.
Qed.

Lemma HROUND : forall A m, 1 <= m ->
  Lconf 0 (S A) [((1 + 4 * m)%nat, (0)%nat)] -->* Hcfg (2 * (Ov (S A) m 0 - 1)) A 0 [].
Proof.
  intros A m Hm.
  eapply evstep_trans; [apply (OUT (S A) 1 m 0 0 []); lia |].
  pose proof (O_pos (S A) m 0 (or_intror Hm)) as HO.
  replace (Ov (S A) m 0) with (S (Ov (S A) m 0 - 1)) at 1 by lia.
  apply Hw.
Qed.

(** ** The run after the start-up (step 1616: 2 5 1^7 15 2 = Lconf 0 2 [(7, 0)]) *)
Lemma W0_pos : 1 <= W0.
Proof. apply G_pos. Qed.

Lemma run_from_1616 : Lconf 0 2 [((7)%nat, (0)%nat)] -->* Hcfg (2 * (Xh - 1)) A2 0 [].
Proof.
  eapply evstep_trans; [exact (ROUND 1 1) |].
  fold W0. fold A1.
  eapply evstep_trans; [exact (ROUND A1 3) |].
  fold W1. fold A2.
  pose proof W0_pos as H0.
  replace (13 + 2 * A1) with (1 + 4 * (W0 + 2)) by (unfold A1; lia).
  apply HROUND. lia.
Qed.
