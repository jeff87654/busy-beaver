(** * Q9 abstract proof, part 3: S-rounds and epochs

    S_l j T = [13, 0, 2^j, 3, 0, T, 1]   (T = list of even blocks),   Term Y K = [Y, 0^K, 1].
    One epoch:  Term (2y) K  -T->  S_l (K-3) [2^m]  (m = 3y+1-K)  -rounds->  S_l j0 T'  -> next terminal / HALT. *)

From Q9 Require Import Q9Defs Q9AbsMath Q9AbsClear.
From BB8 Require Import Individual92.
From Coq Require Import Lia PeanoNat List.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Definition S_l (j : nat) (T : list nat) : list nat := 13 :: 0 :: repeat 2 j ++ 3 :: 0 :: T ++ [1].
Definition Term (Y K : nat) : Q * tape := blk (Y :: repeat 0 K ++ [1]).

Definition x1 : nat := iter 21 (Gq 0) 2.
Definition x2 : nat := iter 21 (Gq 0) 8.

Lemma x1_even : Nat.Even x1.
Proof. unfold x1. apply iter_pres; [apply Gq_even | exists 1; reflexivity]. Qed.

Lemma x2_even : Nat.Even x2.
Proof. unfold x2. apply iter_pres; [apply Gq_even | exists 4; reflexivity]. Qed.

(** T-invariant: T = (t0+2) :: R', all even, t0 :: R' has no two adjacent zeros and ends with s >= 2 blocks 2. *)
Definition TI (T : list nat) (s : nat) : Prop :=
  exists t0 R', T = (t0 + 2) :: R' /\ Forall Nat.Even T /\ NZ (t0 :: R') /\
  (exists u, t0 :: R' = u ++ repeat 2 s) /\ 2 <= s.

Lemma P0 : rule_R0 -> forall d rest, blk (13 :: 0 :: (d + 2) :: rest) -->* blk (x1 :: 1 :: d :: rest).
Proof.
  intros HR0 d rest. pose proof (HR0 1 13 d rest ltac:(lia)) as R.
  eapply evstep_trans; [apply progress_evstep, R |].
  exact (R0_iter HR0 21 2 1 (d :: rest)).
Qed.

Lemma even3p4 : forall x, Nat.Even x -> Nat.Even (3 * x + 4).
Proof. intros x [a ->]. exists (3 * a + 2). lia. Qed.

Lemma S_round : all_rules -> forall j T s, TI T s ->
  exists T', blk (S_l (j + 3) T) -->* blk (S_l j T') /\ TI T' s /\ length T' = S (length T).
Proof.
  intros Hall j T s HT. destruct Hall as (HR0 & HR1 & HR2 & HK2 & HR3 & HX1 & HT0 & HH & HS).
  destruct HT as (t0 & R' & ET & Hev & HNZ & [u Hu] & Hs).
  set (E := 3 * x1 + 4). assert (HE : Nat.Even E) by apply even3p4, x1_even.
  set (L := T ++ [1]).
  assert (S1 : blk (S_l (j + 3) T) -->* blk (8 :: E :: 0 :: 2 :: repeat 2 j ++ 3 :: 0 :: L)).
  { unfold S_l. fold L. replace (j + 3) with (S (S (S j))) by lia.
    eapply evstep_trans; [apply (P0 HR0 0) |].
    apply progress_evstep. exact (HR1 x1 0 (2 :: repeat 2 j ++ 3 :: 0 :: L)). }
  set (bs := E :: 0 :: repeat 2 (S j)).
  assert (Hbs : Forall Nat.Even bs).
  { unfold bs. constructor; [exact HE |]. constructor; [exists 0; reflexivity |].
    apply Forall_forall. intros y Hy. apply repeat_spec in Hy. subst y. exists 1. reflexivity. }
  assert (HNZb : NZ bs).
  { unfold bs. apply NZ_cons; [apply NZ_cons; [apply NZ_rep2 | simpl; lia] | unfold E; lia]. }
  destruct (Clear HR0 8 bs (3 :: 0 :: L) ltac:(exists 4; reflexivity) Hbs HNZb ltac:(unfold bs, E; simpl; lia))
    as [C1 [Z1 Z2]].
  set (Z := clr 0 8 bs) in *.
  assert (Lbs : length bs = j + 3) by (unfold bs; simpl; rewrite repeat_length; lia).
  rewrite Lbs in C1, Z1.
  pose proof (Gok_all HR0 (j + 3) Z 1 (0 :: L) Z1 Z2) as G1.
  set (Z' := Gq (j + 3) Z) in G1.
  assert (HZ' : j + 5 <= Z') by (pose proof (Gq_ge_k2 (j + 3) Z); unfold Z'; lia).
  assert (HZ'e : Nat.Even Z') by (apply Gq_even; exact Z2).
  pose proof (HR3 (j + 3) Z' t0 (R' ++ [1]) ltac:(lia) ltac:(lia)) as R3.
  replace (j + 3 - 3) with j in R3 by lia.
  set (W := 3 * Z' + 6 - 2 * (j + 3)) in R3.
  exists (W :: t0 :: R'). split; [| split].
  - eapply evstep_trans; [exact S1 |].
    eapply evstep_trans; [exact C1 |].
    eapply evstep_trans; [apply progress_evstep; exact G1 |].
    unfold L. rewrite ET. apply progress_evstep. exact R3.
  - exists (W - 2), (t0 :: R'). split; [unfold W; f_equal; lia |].
    split; [| split; [| split; [exists ((W - 2) :: u); rewrite Hu; reflexivity | exact Hs]]].
    + constructor; [| rewrite ET in Hev; inversion Hev as [| ? ? [a Ha] Hev']; constructor; auto].
      * destruct HZ'e as [a Ha]. exists (3 * a + 3 - (j + 3)). unfold W. lia.
      * exists (a - 1). lia.
    + apply NZ_cons; [exact HNZ | unfold W; lia].
  - rewrite ET. reflexivity.
Qed.

Lemma S_rounds : all_rules -> forall r j0 T s, TI T s ->
  exists T', blk (S_l (3 * r + j0) T) -->* blk (S_l j0 T') /\ TI T' s /\ length T' = length T + r.
Proof.
  intros Hall. induction r as [| r IH]; intros j0 T s HT.
  - exists T. split; [apply evstep_refl | split; [exact HT | lia]].
  - replace (3 * S r + j0) with ((3 * r + j0) + 3) by lia.
    destruct (S_round Hall (3 * r + j0) T s HT) as [T1 [R1 [HT1 L1]]].
    destruct (IH j0 T1 s HT1) as [T2 [R2 [HT2 L2]]].
    exists T2. split; [eapply evstep_trans; eassumption | split; [exact HT2 | lia]].
Qed.

(** ** Ones at the halting configuration *)

Definition sym_val (s : Sym) : nat :=
  match s with
  | S0 => 0
  | S1 => 1
  end.

Fixpoint count1 (xs : list Sym) : nat :=
  match xs with
  | [] => 0
  | x :: t => sym_val x + count1 t
  end.

Definition ones (c : Q * tape) (N : nat) : Prop :=
  exists (q : Q) (L R : list Sym) (s : Sym),
    c = (q, (L *> const S0, s, R *> const S0)) /\ N = count1 L + sym_val s + count1 R.

Lemma count1_app : forall xs ys, count1 (xs ++ ys) = count1 xs + count1 ys.
Proof. induction xs; intros; simpl. - reflexivity. - rewrite IHxs. lia. Qed.

Lemma count1_pow : forall xs n, count1 (xs ^^ n) = n * count1 xs.
Proof. induction n; simpl. - reflexivity. - rewrite count1_app, IHn. lia. Qed.

Fixpoint rlist (bs : list nat) : list Sym :=
  match bs with
  | [] => []
  | b :: bs' => S0 :: S0 :: [S1] ^^ b ++ rlist bs'
  end.

Lemma rblocks_eq : forall bs, rblocks bs = rlist bs *> const S0.
Proof.
  induction bs as [| b bs IH]; simpl. - reflexivity.
  - rewrite Str_app_assoc, IH. reflexivity.
Qed.

Lemma count1_rlist : forall bs, count1 (rlist bs) = list_sum bs.
Proof.
  induction bs as [| b bs IH]; simpl. - reflexivity.
  - rewrite count1_app, count1_pow, IH. simpl. lia.
Qed.

Lemma ones_halt : forall x d R, ones (halt_cfg x d R) (3 * x + 11 + d + list_sum R).
Proof.
  intros x d R. exists I, [S0; S0; S1], ([S0; S0; S1; S0; S0] ++ [S1] ^^ (3 * x + 8) ++ rlist (d :: R)), S1.
  split.
  - unfold halt_cfg. rewrite rblocks_eq. rewrite !Str_app_assoc. reflexivity.
  - rewrite !count1_app, count1_pow, count1_rlist. simpl. lia.
Qed.

Lemma list_sum_rep2 : forall s, list_sum (repeat 2 s) = 2 * s.
Proof. induction s; simpl; [reflexivity |]. unfold list_sum in *. simpl in *. lia. Qed.

(** ** Endings of the S phase *)

Lemma Yfacts' : forall k z, S k <= z ->
  f_omega k <= Gq (S k) z /\ 6 * S k + 2 <= Gq (S k) z /\ exists N, Gq (S k) z + 3 = 5 * 3 ^ N.
Proof.
  intros k z Hz. destruct (Yfacts k z Hz) as (A1 & A2 & N & EN & _). split; [exact A1 | split; [exact A2 | eauto]].
Qed.

Lemma End0 : all_rules -> forall T s, TI T s ->
  exists c n, blk (S_l 0 T) -->* c /\ halted tm c /\ ones c n /\ 2 * s < n.
Proof.
  intros Hall T s HT. destruct Hall as (HR0 & HR1 & HR2 & HK2 & HR3 & HX1 & HT0 & HH & HS).
  destruct HT as (t0 & R' & ET & Hev & HNZ & [u Hu] & Hs).
  exists (halt_cfg x1 t0 (R' ++ [1])), (3 * x1 + 11 + t0 + list_sum (R' ++ [1])).
  split; [| split; [apply halt_cfg_halted | split; [apply ones_halt |]]].
  - unfold S_l. rewrite ET. simpl repeat.
    eapply evstep_trans; [apply (P0 HR0 1) |]. exact (HH x1 t0 (R' ++ [1])).
  - assert (E : list_sum (t0 :: R') = list_sum u + 2 * s) by (rewrite Hu, list_sum_app, list_sum_rep2; reflexivity).
    rewrite list_sum_app. simpl in E. simpl. lia.
Qed.

(** common consumption at the end: [x, pre ++ [2], 1] with t0 :: R' = u ++ 2^s *)
Lemma tail_split : forall t0 R' u s, t0 :: R' = u ++ repeat 2 s -> 1 <= s ->
  t0 :: R' = (u ++ repeat 2 (s - 1)) ++ [2].
Proof.
  intros t0 R' u s Hu Hs. rewrite Hu. replace s with (S (s - 1)) at 1 by lia.
  rewrite repeat_snoc, app_assoc. reflexivity.
Qed.

Lemma End1 : all_rules -> forall T s, TI T s ->
  exists Y', blk (S_l 1 T) -->* Term Y' (length T + 2) /\ f_omega (length T) <= Y' /\
  6 * S (length T) + 2 <= Y' /\ exists N, Y' + 3 = 5 * 3 ^ N.
Proof.
  intros Hall T s HT. destruct Hall as (HR0 & HR1 & HR2 & HK2 & HR3 & HX1 & HT0 & HH & HS).
  destruct HT as (t0 & R' & ET & Hev & HNZ & [u Hu] & Hs).
  set (E := 3 * x1 + 4). assert (HE : Nat.Even E) by apply even3p4, x1_even.
  assert (S1 : blk (S_l 1 T) -->* blk (8 :: E :: 1 :: 0 :: T ++ [1])).
  { unfold S_l. simpl repeat.
    eapply evstep_trans; [apply (P0 HR0 0) |].
    apply progress_evstep. exact (HR1 x1 1 (0 :: T ++ [1])). }
  destruct (Clear HR0 8 [E] (1 :: 0 :: T ++ [1]) ltac:(exists 4; reflexivity)
              ltac:(constructor; [exact HE | constructor]) Logic.I ltac:(simpl; unfold E; lia))
    as [C1 [Z1 Z2]].
  set (Z := clr 0 8 [E]) in *. simpl in Z1.
  pose proof (HR2 Z t0 (R' ++ [1]) Z1) as R2.
  rewrite ET in Hev. inversion Hev as [| ? ? Ht0 Hev']. subst.
  assert (Hs1 : 1 <= s) by lia.
  pose proof (tail_split t0 R' u s Hu Hs1) as Hsp.
  set (pre := 14 :: (3 * Z + 2) :: u ++ repeat 2 (s - 1)).
  assert (Epre : 14 :: (3 * Z + 2) :: t0 :: R' = pre ++ [2]) by (unfold pre; rewrite Hsp; reflexivity).
  assert (HNZp : NZ (pre ++ [2])) by (rewrite <- Epre; apply NZ_cons; [apply NZ_cons; [exact HNZ | lia] | simpl; lia]).
  assert (Hevp : Forall Nat.Even pre).
  { assert (Forall Nat.Even (pre ++ [2])) as Hf.
    { rewrite <- Epre. constructor; [exists 7; reflexivity |]. constructor.
      - destruct Z2 as [a Ha]. exists (3 * a + 1). lia.
      - constructor; [destruct Ht0 as [a Ha]; exists (a - 1); lia | exact Hev']. }
    apply Forall_app in Hf. tauto. }
  assert (Lpre : length pre = S (length (t0 :: R'))).
  { unfold pre. pose proof (f_equal (@length nat) Hsp) as HL. rewrite !length_app, repeat_length in HL.
    simpl in HL |- *. rewrite !length_app, repeat_length. simpl in HL. lia. }
  destruct (Clear_top HR0 2 pre [1] ltac:(exists 1; reflexivity) Hevp HNZp ltac:(rewrite <- Epre; simpl; lia))
    as [z [Hz C2]].
  exists (Gq (length pre) z). split; [| rewrite Lpre in *; simpl length in *; apply Yfacts'; lia].
  eapply evstep_trans; [exact S1 |].
  eapply evstep_trans; [exact C1 |].
  eapply evstep_trans; [apply progress_evstep; exact R2 |].
  unfold Term. replace (length (t0 + 2 :: R') + 2) with (S (length pre)) by (rewrite Lpre; simpl; lia).
  replace (2 :: 14 :: (3 * Z + 2) :: t0 :: R' ++ [1]) with (2 :: (pre ++ [2]) ++ [1])
    by (rewrite <- Epre; reflexivity).
  exact C2.
Qed.

Lemma End2 : all_rules -> forall T s, TI T s ->
  exists Y', blk (S_l 2 T) -->* Term Y' (length T + 1) /\ f_omega (length T - 1) <= Y' /\
  6 * length T + 2 <= Y' /\ exists N, Y' + 3 = 5 * 3 ^ N.
Proof.
  intros Hall T s HT. destruct Hall as (HR0 & HR1 & HR2 & HK2 & HR3 & HX1 & HT0 & HH & HS).
  destruct HT as (t0 & R' & ET & Hev & HNZ & [u Hu] & Hs).
  set (E := 3 * x1 + 4). assert (HE : Nat.Even E) by apply even3p4, x1_even.
  assert (S1 : blk (S_l 2 T) -->* blk (8 :: E :: 0 :: 3 :: 0 :: T ++ [1])).
  { unfold S_l. simpl repeat.
    eapply evstep_trans; [apply (P0 HR0 0) |].
    apply progress_evstep. exact (HR1 x1 0 (3 :: 0 :: T ++ [1])). }
  destruct (Clear HR0 8 [E; 0] (3 :: 0 :: T ++ [1]) ltac:(exists 4; reflexivity)
              ltac:(constructor; [exact HE | constructor; [exists 0; reflexivity | constructor]])
              ltac:(simpl; unfold E; lia) ltac:(simpl; unfold E; lia))
    as [C1 [Z1 Z2]].
  set (Z := clr 0 8 [E; 0]) in *. simpl in Z1.
  pose proof (Gok_all HR0 2 Z 1 (0 :: T ++ [1]) Z1 Z2) as G1.
  set (X := Gq 2 Z) in G1.
  assert (HX : 2 <= X) by (pose proof (Gq_ge_k2 2 Z); unfold X; lia).
  assert (HXe : Nat.Even X) by (apply Gq_even; exact Z2).
  rewrite ET in Hev. inversion Hev as [| ? ? Ht0 Hev']. subst.
  pose proof (HK2 X t0 (R' ++ [1]) ltac:(lia)) as K2.
  pose proof (HR1 13 (3 * X) (t0 :: R' ++ [1])) as R1b.
  pose proof (R0_iter HR0 21 8 1 (3 * X :: t0 :: R' ++ [1])) as R0b. fold x2 in R0b.
  pose proof (HX1 x2 (3 * X - 4) (t0 :: R' ++ [1])) as X1.
  replace (3 * X - 4 + 4) with (3 * X) in X1 by lia.
  assert (Hs1 : 1 <= s) by lia.
  pose proof (tail_split t0 R' u s Hu Hs1) as Hsp.
  set (pre := (3 * X - 4) :: u ++ repeat 2 (s - 1)).
  assert (Epre : (3 * X - 4) :: t0 :: R' = pre ++ [2]) by (unfold pre; rewrite Hsp; reflexivity).
  assert (HNZp : NZ (pre ++ [2])) by (rewrite <- Epre; apply NZ_cons; [exact HNZ | simpl; lia]).
  assert (Hevp : Forall Nat.Even pre).
  { assert (Forall Nat.Even (pre ++ [2])) as Hf.
    { rewrite <- Epre. constructor.
      - destruct HXe as [a Ha]. exists (3 * a - 2). lia.
      - constructor; [destruct Ht0 as [a Ha]; exists (a - 1); lia | exact Hev']. }
    apply Forall_app in Hf. tauto. }
  assert (Lpre : length pre = length (t0 :: R')).
  { unfold pre. pose proof (f_equal (@length nat) Hsp) as HL. rewrite !length_app, repeat_length in HL.
    simpl in HL |- *. rewrite !length_app, repeat_length. simpl in HL. lia. }
  assert (H9 : Nat.Even (9 * x2 + 26)) by (destruct x2_even as [a Ha]; exists (9 * a + 13); lia).
  destruct (Clear_top HR0 (9 * x2 + 26) pre [1] H9 Hevp HNZp ltac:(rewrite <- Epre; simpl; lia))
    as [z [Hz C2]].
  exists (Gq (length pre) z).
  split; [| rewrite Lpre in *; simpl length in *; replace (S (length R') - 1) with (length R') by lia;
            apply Yfacts'; lia].
  eapply evstep_trans; [exact S1 |].
  eapply evstep_trans; [exact C1 |].
  eapply evstep_trans; [apply progress_evstep; exact G1 |].
  eapply evstep_trans; [apply progress_evstep; exact K2 |].
  eapply evstep_trans; [apply progress_evstep; exact R1b |].
  eapply evstep_trans; [exact R0b |].
  eapply evstep_trans; [apply progress_evstep; exact X1 |].
  unfold Term. replace (length (t0 + 2 :: R') + 1) with (S (length pre)) by (rewrite Lpre; simpl; lia).
  replace (9 * x2 + 26 :: 3 * X - 4 :: t0 :: R' ++ [1]) with (9 * x2 + 26 :: (pre ++ [2]) ++ [1])
    by (rewrite <- Epre; reflexivity).
  exact C2.
Qed.
