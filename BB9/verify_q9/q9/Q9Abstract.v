(** * Q9 abstract proof, part 4: epochs, the 3-adic descent, halting and the score

    Machine Q9 = 1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH1RZ.
    Everything is proved from the local block rules [all_rules] (Q9Defs.v), taken as a hypothesis.

    Main results (no axioms):
      Theorem q9_halts_from_rules : all_rules -> halts tm c0.
      Theorem q9_score_from_rules : all_rules ->
        exists c N, c0 -->* c /\ halted tm c /\ ones c N /\ f_omega1 (f 3 (f 2 16)) < N.

    Argument.  Terminal moments Term (2y) K = [2y, 0^K, 1] with 2y + 3 = 5 * 3^N.  One epoch
    (Epoch_0/1/2) maps K = 3q+3 to HALT, K = 3q+4 to K' = 3y - 2q - 1, K = 3q+5 to K' = 3y - 2q - 3,
    and the next terminal block is >= f_omega (K' - 2).  With u = 2K + 5:
      u = 3^(a+1) (3s+2)  ==>  u' = 3^a (3s'+2)          (needs N >= a+1)
    and u_4 = 3^(N1-1) (3s+2) after the first three epochs (K_1 = 4), so the run halts in the S phase
    after terminal N1 + 3, having passed N1 + 2 f_omega blow-ups:  sigma > f_omega^(N1+2) (Y1) >= f_omega1 N1,
    with N1 >= f 3 (f 2 16) (from Y1 = clr of [8,0,2,2,2]). *)

From Coq Require Import Lia PeanoNat List ZArith.
From BB8 Require Import Individual92.
From Q9 Require Import Q9Defs Q9AbsMath Q9AbsClear Q9AbsEpoch.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Lemma TI_init : forall m, 3 <= m -> TI (repeat 2 m) (m - 1).
Proof.
  intros m Hm. exists 0, (repeat 2 (m - 1)). split; [| split; [| split; [| split]]].
  - replace m with (S (m - 1)) at 1 by lia. reflexivity.
  - apply Forall_forall. intros y Hy. apply repeat_spec in Hy. subst y. exists 1. reflexivity.
  - apply NZ_cons; [apply NZ_rep2 |]. intros _. replace (m - 1) with (S (m - 2)) by lia. simpl. lia.
  - exists [0]. reflexivity.
  - lia.
Qed.

Lemma Epoch_start : all_rules -> forall y K, 3 <= K -> 3 * K <= 2 * y ->
  Term (2 * y) K -->* blk (S_l (K - 3) (repeat 2 (3 * y + 1 - K))) /\ TI (repeat 2 (3 * y + 1 - K)) (3 * y - K).
Proof.
  intros Hall y K HK HKy. pose proof Hall as (HR0 & HR1 & HR2 & HK2 & HR3 & HX1 & HT0 & HH & HS).
  split.
  - apply progress_evstep. exact (HT0 K y HK ltac:(lia)).
  - replace (3 * y - K) with (3 * y + 1 - K - 1) by lia. apply TI_init. lia.
Qed.

Lemma Epoch_0 : all_rules -> forall y K q, K = 3 * q + 3 -> 3 * K <= 2 * y ->
  exists c n, Term (2 * y) K -->* c /\ halted tm c /\ ones c n /\ 2 * y < n.
Proof.
  intros Hall y K q EK HKy.
  destruct (Epoch_start Hall y K ltac:(lia) HKy) as [R1 HT].
  replace (K - 3) with (3 * q + 0) in R1 by lia.
  destruct (S_rounds Hall q 0 _ _ HT) as [T' [R2 [HT' _]]].
  destruct (End0 Hall T' _ HT') as (c & n & R3 & Hc & Ho & Hn).
  exists c, n. split; [| split; [exact Hc | split; [exact Ho | lia]]].
  eapply evstep_trans; [exact R1 |]. eapply evstep_trans; [exact R2 | exact R3].
Qed.

Lemma Epoch_1 : all_rules -> forall y K q, K = 3 * q + 4 -> 3 * K <= 2 * y ->
  exists Y', Term (2 * y) K -->* Term Y' (3 * y - 2 * q - 1) /\ f_omega (3 * y - 2 * q - 3) <= Y' /\
  6 * (3 * y - 2 * q - 2) + 2 <= Y' /\ exists N, Y' + 3 = 5 * 3 ^ N.
Proof.
  intros Hall y K q EK HKy.
  destruct (Epoch_start Hall y K ltac:(lia) HKy) as [R1 HT].
  replace (K - 3) with (3 * q + 1) in R1 by lia.
  destruct (S_rounds Hall q 1 _ _ HT) as [T' [R2 [HT' LT']]].
  rewrite repeat_length in LT'.
  destruct (End1 Hall T' _ HT') as (Y' & R3 & B1 & B2 & B3).
  exists Y'. rewrite LT' in R3, B1, B2.
  replace (3 * y + 1 - K + q + 2) with (3 * y - 2 * q - 1) in R3 by lia.
  replace (3 * y + 1 - K + q) with (3 * y - 2 * q - 3) in B1 by lia.
  split; [| split; [exact B1 | split; [lia | exact B3]]].
  eapply evstep_trans; [exact R1 |]. eapply evstep_trans; [exact R2 | exact R3].
Qed.

Lemma Epoch_2 : all_rules -> forall y K q, K = 3 * q + 5 -> 3 * K <= 2 * y ->
  exists Y', Term (2 * y) K -->* Term Y' (3 * y - 2 * q - 3) /\ f_omega (3 * y - 2 * q - 5) <= Y' /\
  6 * (3 * y - 2 * q - 4) + 2 <= Y' /\ exists N, Y' + 3 = 5 * 3 ^ N.
Proof.
  intros Hall y K q EK HKy.
  destruct (Epoch_start Hall y K ltac:(lia) HKy) as [R1 HT].
  replace (K - 3) with (3 * q + 2) in R1 by lia.
  destruct (S_rounds Hall q 2 _ _ HT) as [T' [R2 [HT' LT']]].
  rewrite repeat_length in LT'.
  destruct (End2 Hall T' _ HT') as (Y' & R3 & B1 & B2 & B3).
  exists Y'. rewrite LT' in R3, B1, B2.
  replace (3 * y + 1 - K + q + 1) with (3 * y - 2 * q - 3) in R3 by lia.
  replace (3 * y + 1 - K + q - 1) with (3 * y - 2 * q - 5) in B1 by lia.
  split; [| split; [exact B1 | split; [lia | exact B3]]].
  eapply evstep_trans; [exact R1 |]. eapply evstep_trans; [exact R2 | exact R3].
Qed.

(** ** Small arithmetic helpers *)

Lemma pow3_le_inv : forall a b, 3 ^ a <= 3 ^ b -> a <= b.
Proof.
  intros a b H. destruct (Nat.le_gt_cases a b) as [| Hlt]; [assumption |].
  pose proof (Nat.pow_lt_mono_r 3 b a ltac:(lia) Hlt). lia.
Qed.

Lemma form_N_mono : forall Y Y' N N', Y + 3 = 5 * 3 ^ N -> Y' + 3 = 5 * 3 ^ N' -> Y <= Y' -> N <= N'.
Proof. intros. apply pow3_le_inv. lia. Qed.

Lemma half_of_form : forall Y N, Y + 3 = 5 * 3 ^ N -> exists y, Y = 2 * y.
Proof. intros Y N E. destruct (form_even Y N E) as [y Hy]. exists y. exact Hy. Qed.

(** ** The 3-adic descent *)

Lemma Descent : all_rules -> forall a y K N (s : Z),
  2 * y + 3 = 5 * 3 ^ N -> a <= N -> 3 <= K -> 3 * K <= 2 * y ->
  (2 * Z.of_nat K + 5 = Z.of_nat (3 ^ a) * (3 * s + 2))%Z ->
  exists c n, Term (2 * y) K -->* c /\ halted tm c /\ ones c n /\ iter a f_omega (2 * y) < n.
Proof.
  intros Hall. induction a as [| a IH]; intros y K N s EY HaN HK HKy Eu.
  - rewrite Nat.pow_0_r in Eu.
    assert (Eq : exists q, K = 3 * q + 3).
    { exists (K / 3 - 1). pose proof (Nat.div_mod K 3 ltac:(lia)). pose proof (Nat.mod_upper_bound K 3 ltac:(lia)).
      lia. }
    destruct Eq as [q Eq].
    destruct (Epoch_0 Hall y K q Eq HKy) as (c & n & R & Hc & Ho & Hn).
    exists c, n. simpl. auto.
  - rewrite Nat.pow_succ_r' in Eu.
    assert (Eq : exists q, K = 3 * q + 5).
    { exists (K / 3 - 1). pose proof (Nat.div_mod K 3 ltac:(lia)). pose proof (Nat.mod_upper_bound K 3 ltac:(lia)).
      set (P := Z.of_nat (3 ^ a)) in Eu. rewrite Nat2Z.inj_mul in Eu.
      assert (HKm : (2 * Z.of_nat K + 5 = 3 * (P * (3 * s + 2)))%Z) by (rewrite Eu; lia).
      lia. }
    destruct Eq as [q Eq].
    destruct (Epoch_2 Hall y K q Eq HKy) as (Y' & R1 & B1 & B2 & [N' EN']).
    destruct (half_of_form Y' N' EN') as [y' Ey']. subst Y'.
    assert (Hy : 2 * y <= 3 * y - 2 * q - 5) by lia.
    pose proof (f_omega_mono _ _ Hy) as Hfw. pose proof (f_omega_id (2 * y)).
    assert (HNN : N <= N') by (apply (form_N_mono (2 * y) (2 * y') N N'); [exact EY | exact EN' | lia]).
    (* new residue *)
    assert (E3 : 3 ^ N = 3 ^ a * 3 ^ (N - a - 1) * 3).
    { replace N with (a + (N - a - 1) + 1) at 1 by lia. rewrite !Nat.pow_add_r, Nat.pow_1_r. reflexivity. }
    set (s' := (15 * Z.of_nat (3 ^ (N - a - 1)) - 2 * s - 2)%Z).
    assert (Eu' : (2 * Z.of_nat (3 * y - 2 * q - 3) + 5 = Z.of_nat (3 ^ a) * (3 * s' + 2))%Z).
    { unfold s'. rewrite E3 in EY. rewrite Eq in Eu.
      apply (f_equal Z.of_nat) in EY. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul in EY.
      rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul in Eu.
      rewrite !Nat2Z.inj_sub by lia. rewrite !Nat2Z.inj_mul.
      set (P := Z.of_nat (3 ^ a)) in *. set (Q := Z.of_nat (3 ^ (N - a - 1))) in *.
      change (Z.of_nat 2) with 2%Z in *. change (Z.of_nat 3) with 3%Z in *. change (Z.of_nat 5) with 5%Z in *.
      assert (X1 : (3 * P * (3 * s + 2) = 9 * (P * s) + 6 * P)%Z) by ring.
      assert (X2 : (5 * (P * Q * 3) = 15 * (P * Q))%Z) by ring.
      assert (X3 : (P * (3 * (15 * Q - 2 * s - 2) + 2) = 45 * (P * Q) - 6 * (P * s) - 4 * P)%Z) by ring.
      rewrite X1 in Eu. rewrite X2 in EY. rewrite X3.
      remember (P * Q)%Z as PQ eqn:EPQ. remember (P * s)%Z as PS eqn:EPS. clear EPQ EPS X1 X2 X3.
      lia. }
    destruct (IH y' (3 * y - 2 * q - 3) N' s' EN' ltac:(lia) ltac:(lia) ltac:(lia) Eu') as (c & n & R2 & Hc & Ho & Hn).
    exists c, n. split; [eapply evstep_trans; eassumption | split; [exact Hc | split; [exact Ho |]]].
    rewrite iter_S'. pose proof (iter_mono_x f_omega f_omega_mono a (f_omega (2 * y)) (2 * y') ltac:(lia)). lia.
Qed.

(** ** The first three epochs *)

Lemma first_epochs : all_rules -> forall y1 N1, 2 * y1 + 3 = 5 * 3 ^ N1 -> 1 <= N1 -> 6 <= y1 ->
  exists c n, Term (2 * y1) 4 -->* c /\ halted tm c /\ ones c n /\ iter (N1 + 2) f_omega (2 * y1) < n.
Proof.
  intros Hall y1 N1 EY1 HN1 Hy1.
  (* y1 = 3 w *)
  assert (E1 : 3 ^ N1 = 3 * 3 ^ (N1 - 1)) by (rewrite <- Nat.pow_succ_r'; f_equal; lia).
  set (A := 3 ^ (N1 - 1)) in E1.
  assert (Hw : exists w, y1 = 3 * w) by (exists (y1 / 3); pose proof (Nat.div_mod y1 3 ltac:(lia));
                                          pose proof (Nat.mod_upper_bound y1 3 ltac:(lia)); lia).
  destruct Hw as [w Ew].
  (* epoch 1: K = 4 *)
  destruct (Epoch_1 Hall y1 4 0 eq_refl ltac:(lia)) as (Y2 & R1 & B1 & B2 & [N2 EN2]).
  destruct (half_of_form Y2 N2 EN2) as [y2 Ey2]. subst Y2.
  replace (3 * y1 - 2 * 0 - 1) with (3 * (3 * w - 2) + 5) in R1 by lia.
  (* epoch 2 *)
  destruct (Epoch_2 Hall y2 (3 * (3 * w - 2) + 5) (3 * w - 2) eq_refl ltac:(lia)) as (Y3 & R2 & C1 & C2 & [N3 EN3]).
  destruct (half_of_form Y3 N3 EN3) as [y3 Ey3]. subst Y3.
  replace (3 * y2 - 2 * (3 * w - 2) - 3) with (3 * (y2 - 2 * w - 1) + 4) in R2 by lia.
  (* epoch 3 *)
  destruct (Epoch_1 Hall y3 (3 * (y2 - 2 * w - 1) + 4) (y2 - 2 * w - 1) eq_refl ltac:(lia))
    as (Y4 & R3 & D1 & D2 & [N4 EN4]).
  destruct (half_of_form Y4 N4 EN4) as [y4 Ey4]. subst Y4.
  set (K4 := 3 * y3 - 2 * (y2 - 2 * w - 1) - 1) in *.
  (* growth *)
  pose proof (f_omega_mono (2 * y1) (3 * y1 - 2 * 0 - 3) ltac:(lia)) as G1.
  pose proof (f_omega_mono (2 * y2) (3 * y2 - 2 * (3 * w - 2) - 5) ltac:(lia)) as G2.
  pose proof (f_omega_mono (2 * y3) (3 * y3 - 2 * (y2 - 2 * w - 1) - 3) ltac:(lia)) as G3.
  pose proof (f_omega_id (2 * y1)). pose proof (f_omega_id (2 * y2)). pose proof (f_omega_id (2 * y3)).
  assert (HN2 : N1 <= N2) by (apply (form_N_mono (2 * y1) (2 * y2)); [exact EY1 | exact EN2 | lia]).
  assert (HN3 : N2 <= N3) by (apply (form_N_mono (2 * y2) (2 * y3)); [exact EN2 | exact EN3 | lia]).
  assert (HN4 : N3 <= N4) by (apply (form_N_mono (2 * y3) (2 * y4)); [exact EN3 | exact EN4 | lia]).
  (* residue of u4 *)
  assert (E2 : 3 ^ N2 = 3 * A * 3 ^ (N2 - N1)).
  { unfold A. rewrite <- Nat.mul_assoc, <- Nat.pow_add_r, <- Nat.pow_succ_r'. f_equal. lia. }
  assert (E3 : 3 ^ N3 = 3 * A * 3 ^ (N3 - N1)).
  { unfold A. rewrite <- Nat.mul_assoc, <- Nat.pow_add_r, <- Nat.pow_succ_r'. f_equal. lia. }
  set (B := 3 ^ (N2 - N1)) in E2. set (C := 3 ^ (N3 - N1)) in E3.
  set (s := (15 * Z.of_nat C - 10 * Z.of_nat B + 6)%Z).
  assert (Eu : (2 * Z.of_nat K4 + 5 = Z.of_nat A * (3 * s + 2))%Z).
  { unfold K4, s. rewrite E1 in EY1. rewrite E2 in EN2. rewrite E3 in EN3. subst y1.
    apply (f_equal Z.of_nat) in EY1, EN2, EN3. rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_mul in EY1, EN2, EN3.
    rewrite ?Nat2Z.inj_sub by lia. rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_mul.
    rewrite ?Nat2Z.inj_sub by lia. rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_mul.
    set (Az := Z.of_nat A) in *. set (Bz := Z.of_nat B) in *. set (Cz := Z.of_nat C) in *.
    change (Z.of_nat 1) with 1%Z in *. change (Z.of_nat 2) with 2%Z in *. change (Z.of_nat 3) with 3%Z in *.
    change (Z.of_nat 5) with 5%Z in *.
    assert (X1 : (5 * (3 * Az * Bz) = 15 * (Az * Bz))%Z) by ring.
    assert (X2 : (5 * (3 * Az * Cz) = 15 * (Az * Cz))%Z) by ring.
    assert (X3 : (Az * (3 * (15 * Cz - 10 * Bz + 6) + 2) = 45 * (Az * Cz) - 30 * (Az * Bz) + 20 * Az)%Z) by ring.
    rewrite X1 in EN2. rewrite X2 in EN3. rewrite X3.
    remember (Az * Bz)%Z as AB eqn:EAB. remember (Az * Cz)%Z as AC eqn:EAC. clear EAB EAC X1 X2 X3.
    lia. }
  destruct (Descent Hall (N1 - 1) y4 K4 N4 s EN4 ltac:(lia) ltac:(lia) ltac:(lia) Eu)
    as (c & n & R4 & Hc & Ho & Hn).
  exists c, n. split; [| split; [exact Hc | split; [exact Ho |]]].
  - eapply evstep_trans; [exact R1 |]. eapply evstep_trans; [exact R2 |].
    eapply evstep_trans; [exact R3 | exact R4].
  - replace (N1 + 2) with ((N1 - 1) + 3) by lia. rewrite iter_add.
    apply (Nat.le_lt_trans _ (iter (N1 - 1) f_omega (2 * y4))); [| exact Hn].
    apply iter_mono_x; [apply f_omega_mono |].
    change (iter 3 f_omega (2 * (3 * w))) with (f_omega (f_omega (f_omega (2 * (3 * w))))).
    pose proof (f_omega_mono _ _ (Nat.le_trans _ _ _ G1 B1)) as M1.
    pose proof (f_omega_mono _ _ (Nat.le_trans _ _ _ M1 (Nat.le_trans _ _ _ G2 C1))) as M2.
    exact (Nat.le_trans _ _ _ M2 (Nat.le_trans _ _ _ G3 D1)).
Qed.

(** ** Start: blank tape -> Term Y1 4 *)

Lemma start_terminal : all_rules ->
  exists y1 N1, c0 -->* Term (2 * y1) 4 /\ 2 * y1 + 3 = 5 * 3 ^ N1 /\ f 3 (f 2 16) <= N1 /\ 6 <= y1.
Proof.
  intros Hall. pose proof Hall as (HR0 & HR1 & HR2 & HK2 & HR3 & HX1 & HT0 & HH & HS).
  destruct (Clear HR0 8 [0; 2; 2; 2] [1] ltac:(exists 4; reflexivity)
              ltac:(repeat constructor; [exists 0 | exists 1 | exists 1 | exists 1]; reflexivity)
              ltac:(simpl; lia) ltac:(intros; lia)) as [C _].
  assert (EY : clr 0 8 [0; 2; 2; 2] = Gq 3 (Gq 2 (Gq 1 8))) by reflexivity.
  rewrite EY in C.
  set (Z := Gq 2 (Gq 1 8)) in *.
  assert (HZ : 6 <= Z) by (pose proof (Gq_ge6 2 (Gq 1 8)); unfold Z; lia).
  destruct (Gq_split 2 Z HZ) as [v [Ev Hv]].
  pose proof (f_id 3 Z).
  destruct (G_form 2 v ltac:(lia) ltac:(lia)) as [N1 [EN1 HvN]].
  rewrite <- Ev in EN1.
  destruct (half_of_form _ _ EN1) as [y1 Ey1].
  pose proof (Gq_ge6 3 Z).
  exists y1, N1. split; [| split; [rewrite <- Ey1; exact EN1 | split; [| lia]]].
  - eapply evstep_trans; [exact HS |]. unfold Term. rewrite <- Ey1. exact C.
  - (* f 3 (f 2 16) <= f 3 Z <= v <= N1 *)
    assert (H16 : 16 <= Gq 1 8) by (pose proof (G_f 1 8 ltac:(lia)) as Hg; rewrite f1 in Hg; lia).
    assert (HfZ : f 2 (Gq 1 8) <= Z) by (apply G_f; lia).
    exact (Nat.le_trans _ _ _ (f_mono 3 _ _ (Nat.le_trans _ _ _ (f_mono 2 _ _ H16) HfZ))
             (Nat.le_trans _ _ _ Hv HvN)).
Qed.

(** ** Main theorems *)

Theorem q9_score_from_rules : all_rules ->
  exists c N, c0 -->* c /\ halted tm c /\ ones c N /\ f_omega1 (f 3 (f 2 16)) < N.
Proof.
  intros Hall.
  destruct (start_terminal Hall) as (y1 & N1 & R0 & EY1 & HM & Hy1).
  assert (HN1 : 1 <= N1) by (pose proof (f_id 3 (f 2 16)); pose proof (f_id 2 16); lia).
  destruct (first_epochs Hall y1 N1 EY1 HN1 Hy1) as (c & n & R & Hc & Ho & Hn).
  exists c, n. split; [eapply evstep_trans; eassumption | split; [exact Hc | split; [exact Ho |]]].
  apply (Nat.le_lt_trans _ _ _ (f_omega1_mono _ _ HM)).
  apply (Nat.le_lt_trans _ (iter (N1 + 2) f_omega (2 * y1))); [| exact Hn].
  unfold f_omega1.
  assert (HY : N1 <= 2 * y1).
  { pose proof (Nat.pow_gt_lin_r 3 N1 ltac:(lia)). lia. }
  transitivity (iter N1 f_omega (2 * y1)).
  - apply iter_mono_x; [apply f_omega_mono | exact HY].
  - apply iter_mono_n; [apply f_omega_id | lia].
Qed.

Theorem q9_halts_from_rules : all_rules -> halts tm c0.
Proof.
  intros Hall. destruct (q9_score_from_rules Hall) as (c & N & R & Hc & _).
  exact (halted_evstep_halts tm c0 c R Hc).
Qed.

Print Assumptions q9_halts_from_rules.
Print Assumptions q9_score_from_rules.
