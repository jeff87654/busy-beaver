(** * Q9 abstract proof, part 2: the consumption macro from [rule_R0]

    [clr p acc bs] = block 0 after clearing [bs] (blocks p+1 .. p+|bs|) starting from
    [acc :: 0^p ++ bs]:  clr p acc (b :: bs) = clr (p+1) ((Gq p)^(b/2) acc) bs.
    Main results:
      Gok   : [X, 0^n, d+2, R] -->+ [Gq n X, 0^n, d, R]           (n <= X, X even)
      Clear : [x, bs, R] -->* [clr 0 x bs, 0^|bs|, R]   (bs even, no two adjacent zeros, x >= 1 if bs starts with 0)
    with growth facts for the result. *)

From Q9 Require Import Q9Defs Q9AbsMath.
From BB8 Require Import Individual92.
From Coq Require Import Lia PeanoNat List Wf_nat.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Fixpoint clr (p acc : nat) (bs : list nat) : nat :=
  match bs with
  | [] => acc
  | b :: bs' => clr (S p) (iter (b / 2) (Gq p) acc) bs'
  end.

Fixpoint okF (p acc : nat) (bs : list nat) : Prop :=
  match bs with
  | [] => True
  | b :: bs' => (2 <= b -> p <= acc) /\ okF (S p) (iter (b / 2) (Gq p) acc) bs'
  end.

Lemma clr_cons : forall p acc b bs, clr p acc (b :: bs) = clr (S p) (iter (b / 2) (Gq p) acc) bs.
Proof. reflexivity. Qed.

Lemma okF_cons : forall p acc b bs,
  okF p acc (b :: bs) = ((2 <= b -> p <= acc) /\ okF (S p) (iter (b / 2) (Gq p) acc) bs).
Proof. reflexivity. Qed.

Lemma half2 : forall m, (2 * m) / 2 = m.
Proof. intros m. rewrite Nat.mul_comm. apply Nat.div_mul. lia. Qed.

Lemma repeat_S_app : forall {A} (a : A) p l, repeat a p ++ a :: l = repeat a (S p) ++ l.
Proof. intros A a p l. induction p; simpl. - reflexivity. - rewrite IHp. reflexivity. Qed.

Lemma repeat_snoc : forall {A} (a : A) k, repeat a (S k) = repeat a k ++ [a].
Proof. intros. rewrite <- repeat_cons. reflexivity. Qed.

Lemma clr_app_last : forall bs p acc b,
  clr p acc (bs ++ [b]) = iter (b / 2) (Gq (p + length bs)) (clr p acc bs).
Proof.
  induction bs as [| b0 bs IH]; intros p acc b; simpl.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. rewrite Nat.add_succ_r. reflexivity.
Qed.

Lemma okF_app_last : forall bs p acc b,
  okF p acc bs -> (2 <= b -> p + length bs <= clr p acc bs) -> okF p acc (bs ++ [b]).
Proof.
  induction bs as [| b0 bs IH]; intros p acc b Hok Hb; simpl in *.
  - split; [rewrite Nat.add_0_r in Hb; exact Hb | exact Logic.I].
  - destruct Hok as [H1 H2]. split; [exact H1 |]. apply IH; [exact H2 |].
    rewrite Nat.add_succ_r in Hb. exact Hb.
Qed.

Lemma clr_even : forall bs p acc, Nat.Even acc -> Nat.Even (clr p acc bs).
Proof.
  induction bs as [| b bs IH]; intros p acc Ha; simpl. - exact Ha.
  - apply IH. apply iter_pres; [apply Gq_even | exact Ha].
Qed.

Lemma clr_ge : forall bs p acc, acc <= clr p acc bs.
Proof.
  induction bs as [| b bs IH]; intros p acc. - simpl. lia.
  - rewrite clr_cons. pose proof (iter_ge (Gq p) (Gq_id p) (b / 2) acc). specialize (IH (S p) (iter (b / 2) (Gq p) acc)). lia.
Qed.

Lemma clr_rep2 : forall k, clr 0 2 (repeat 2 k) = Hq k.
Proof.
  induction k. - rewrite Hq_0. reflexivity.
  - rewrite repeat_snoc, clr_app_last, IHk, repeat_length, Hq_S. reflexivity.
Qed.

Lemma okF_rep2 : forall k, okF 0 2 (repeat 2 k).
Proof.
  induction k. - exact Logic.I.
  - rewrite repeat_snoc. apply okF_app_last; [exact IHk |].
    intros _. rewrite clr_rep2, repeat_length. pose proof (Hq_ge k). lia.
Qed.

Definition Gok_prop (n : nat) : Prop := forall X d rest, n <= X -> Nat.Even X ->
  blk (X :: repeat 0 n ++ (d + 2) :: rest) -->+ blk (Gq n X :: repeat 0 n ++ d :: rest).

Lemma iterG : forall n, Gok_prop n -> forall k X rest, n <= X -> Nat.Even X ->
  blk (X :: repeat 0 n ++ (2 * k) :: rest) -->* blk (iter k (Gq n) X :: repeat 0 n ++ 0 :: rest).
Proof.
  intros n Hn. induction k as [| k IH]; intros X rest HX HE.
  - rewrite Nat.mul_0_r. apply evstep_refl.
  - replace (2 * S k) with (2 * k + 2) by lia.
    eapply evstep_trans; [apply progress_evstep, Hn; assumption |].
    rewrite iter_S'. apply IH.
    + pose proof (Gq_id n X). lia.
    + apply Gq_even. exact HE.
Qed.

Lemma Clear_gen : forall n, (forall k, k < n -> Gok_prop k) ->
  forall bs p acc rest, p + length bs <= n -> Forall Nat.Even bs -> Nat.Even acc -> okF p acc bs ->
  blk (acc :: repeat 0 p ++ bs ++ rest) -->* blk (clr p acc bs :: repeat 0 (p + length bs) ++ rest).
Proof.
  intros n Hn. induction bs as [| b bs IH]; intros p acc rest Hlen Hev Ha Hok.
  - rewrite app_nil_l, Nat.add_0_r. apply evstep_refl.
  - inversion Hev as [| ? ? [k Hk] Hev']. subst b.
    destruct Hok as [Hside Hok]. rewrite clr_cons, half2. rewrite half2 in Hok.
    replace (p + length (2 * k :: bs)) with (S p + length bs) by (simpl; lia).
    simpl in Hlen. rewrite <- app_comm_cons.
    destruct k as [| k'].
    + simpl iter. rewrite Nat.mul_0_r, repeat_S_app. apply IH; auto. lia.
    + eapply evstep_trans.
      { apply iterG; [apply Hn; lia | apply Hside; lia | exact Ha]. }
      rewrite repeat_S_app. apply IH; auto.
      * lia.
      * apply iter_pres; [apply Gq_even | exact Ha].
Qed.

Lemma Gok_all : rule_R0 -> forall n, Gok_prop n.
Proof.
  intros HR0. induction n as [n IHn] using lt_wf_ind.
  destruct n as [| n'].
  - intros X d rest HX HE. pose proof (HR0 0 X d rest (Nat.le_0_l X)) as R.
    rewrite Gq_0. replace (3 * X + 6 - 2 * 0) with (3 * X + 6) in R by lia. exact R.
  - intros X d rest HX HE. pose proof (HR0 (S n') X d rest HX) as R.
    set (V := 3 * X + 6 - 2 * S n') in R.
    eapply progress_evstep_trans; [exact R |].
    assert (Hc := Clear_gen (S n') IHn (repeat 2 n' ++ [V]) 0 2 (d :: rest)).
    rewrite <- app_assoc in Hc. simpl app in Hc.
    rewrite length_app, repeat_length in Hc. simpl length in Hc.
    rewrite clr_app_last, clr_rep2, repeat_length in Hc. simpl in Hc.
    rewrite Gq_S. replace (S (n' + 1)) with (S (S n')) in Hc by lia.
    replace (n' + 1) with (S n') in Hc by lia.
    apply Hc.
    + lia.
    + apply Forall_app. split.
      * apply Forall_forall. intros y Hy. apply repeat_spec in Hy. subst y. exists 1. reflexivity.
      * constructor; [| constructor]. destruct HE as [a Ha]. exists (3 * a + 3 - S n'). unfold V. lia.
    + exists 1. reflexivity.
    + apply okF_app_last; [apply okF_rep2 |]. intros _.
      rewrite clr_rep2, repeat_length. pose proof (Hq_ge n'). simpl. lia.
Qed.

(** ** Consumption with a sufficient side condition: no two adjacent zero blocks *)

Fixpoint NZ (l : list nat) : Prop :=
  match l with
  | b :: ((b' :: _) as l') => (b = 0 -> b' <> 0) /\ NZ l'
  | _ => True
  end.

Lemma NZ_tl : forall b l, NZ (b :: l) -> NZ l.
Proof. intros b [| b' l] H; simpl in *; [exact Logic.I | tauto]. Qed.

Lemma NZ_hd : forall l, NZ (0 :: l) -> hd 1 l <> 0.
Proof. intros [| b' l] H; simpl in *; [lia | tauto]. Qed.

Lemma NZ_cons : forall b l, NZ l -> (b = 0 -> hd 1 l <> 0) -> NZ (b :: l).
Proof. intros b [| b' l] H1 H2; simpl in *; [exact Logic.I | tauto]. Qed.

Lemma NZ_app_l : forall l1 l2, NZ (l1 ++ l2) -> NZ l1.
Proof.
  induction l1 as [| b l1 IH]; intros l2 H; simpl in *; [exact Logic.I |].
  destruct l1 as [| b' l1']; [exact Logic.I |]. simpl in H. destruct H as [H1 H2]. split; [exact H1 |].
  apply (IH l2). exact H2.
Qed.

Lemma NZ_rep2 : forall k, NZ (repeat 2 k).
Proof.
  induction k; [exact Logic.I |]. simpl. destruct k; [exact Logic.I |]. split; [lia | exact IHk].
Qed.

Lemma okF_NZ : forall bs p acc, Forall Nat.Even bs -> NZ bs -> p <= acc -> (hd 1 bs = 0 -> S p <= acc) ->
  okF p acc bs /\ p + length bs <= clr p acc bs.
Proof.
  induction bs as [| b bs IH]; intros p acc Hev HNZ Hp Hh.
  - simpl. split; [exact Logic.I | lia].
  - inversion Hev as [| ? ? [k Hk] Hev']. subst b. simpl in Hh.
    rewrite clr_cons, okF_cons, half2.
    destruct k as [| k'].
    + simpl iter. specialize (Hh eq_refl).
      assert (hd 1 bs <> 0) by (apply NZ_hd; exact HNZ).
      destruct (IH (S p) acc Hev' (NZ_tl _ _ HNZ) Hh ltac:(lia)) as [I1 I2].
      split; [split; [lia | exact I1] |]. simpl. lia.
    + pose proof (Gq_ge_k2 p (iter k' (Gq p) acc)).
      change (iter (S k') (Gq p) acc) with (Gq p (iter k' (Gq p) acc)).
      destruct (IH (S p) (Gq p (iter k' (Gq p) acc)) Hev' (NZ_tl _ _ HNZ) ltac:(lia) ltac:(lia)) as [I1 I2].
      split; [split; [lia | exact I1] |]. simpl. lia.
Qed.

Theorem Clear : rule_R0 -> forall x bs rest, Nat.Even x -> Forall Nat.Even bs -> NZ bs ->
  (hd 1 bs = 0 -> 1 <= x) ->
  blk (x :: bs ++ rest) -->* blk (clr 0 x bs :: repeat 0 (length bs) ++ rest) /\
  length bs <= clr 0 x bs /\ Nat.Even (clr 0 x bs).
Proof.
  intros HR0 x bs rest Hx Hev HNZ Hh.
  destruct (okF_NZ bs 0 x Hev HNZ (Nat.le_0_l x) Hh) as [Hok Hlen].
  split; [| split; [exact Hlen | apply clr_even; exact Hx]].
  apply (Clear_gen (length bs) (fun k _ => Gok_all HR0 k) bs 0 x rest (le_n _) Hev Hx Hok).
Qed.

(** Consumption whose last block is 2: the result is [Gq (|pre|) z] with z >= |pre|. *)
Theorem Clear_top : rule_R0 -> forall x pre rest, Nat.Even x -> Forall Nat.Even pre -> NZ (pre ++ [2]) ->
  (hd 1 (pre ++ [2]) = 0 -> 1 <= x) ->
  exists z, length pre <= z /\
  blk (x :: (pre ++ [2]) ++ rest) -->* blk (Gq (length pre) z :: repeat 0 (S (length pre)) ++ rest).
Proof.
  intros HR0 x pre rest Hx Hev HNZ Hh.
  assert (Hev2 : Forall Nat.Even (pre ++ [2])).
  { apply Forall_app. split; [exact Hev | constructor; [exists 1; reflexivity | constructor]]. }
  destruct (Clear HR0 x (pre ++ [2]) rest Hx Hev2 HNZ Hh) as [Hrun _].
  rewrite clr_app_last, length_app in Hrun. simpl in Hrun.
  assert (Hpre : length pre <= clr 0 x pre).
  { destruct pre as [| b pre'].
    - simpl. lia.
    - apply (okF_NZ (b :: pre') 0 x Hev (NZ_app_l _ _ HNZ) (Nat.le_0_l x)).
      intros E. apply Hh. simpl in *. exact E. }
  exists (clr 0 x pre). split; [exact Hpre |].
  replace (length pre + 1) with (S (length pre)) in Hrun by lia. exact Hrun.
Qed.

(** R0 with i = 0, iterated: [x, c + 2k, R] -->* [(Gq 0)^k x, c, R]. *)
Lemma R0_iter : rule_R0 -> forall k x c rest,
  blk (x :: (c + 2 * k) :: rest) -->* blk (iter k (Gq 0) x :: c :: rest).
Proof.
  intros HR0. induction k as [| k IH]; intros x c rest.
  - rewrite Nat.mul_0_r, Nat.add_0_r. apply evstep_refl.
  - replace (c + 2 * S k) with ((c + 2 * k) + 2) by lia.
    pose proof (HR0 0 x (c + 2 * k) rest (Nat.le_0_l x)) as R.
    replace (3 * x + 6 - 2 * 0) with (Gq 0 x) in R by (rewrite Gq_0; lia).
    eapply evstep_trans; [apply progress_evstep, R |].
    rewrite iter_S'. apply IH.
Qed.

(** Growth facts for a terminal block [Gq (S k) z], z >= S k. *)
Lemma Yfacts : forall k z, S k <= z ->
  f_omega k <= Gq (S k) z /\ 6 * S k + 2 <= Gq (S k) z /\ exists N, Gq (S k) z + 3 = 5 * 3 ^ N /\ z <= N.
Proof.
  intros k z Hz. split; [apply Gq_ge_fw; exact Hz |]. split.
  - pose proof (Gq_ge_H (S k) z ltac:(lia) Hz). pose proof (Hq_ge (S k)). lia.
  - apply G_form; lia.
Qed.
