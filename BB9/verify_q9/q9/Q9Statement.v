(** * Q9Statement.v : what is proved about the BB(9) machine Q9, in terms of Q9Defs.v ([tm]), Q9AbsEpoch.v
    ([ones], [count1], [sym_val]), Q9AbsMath.v ([iter], [f], [f_omega], [f_omega1]), Q9Bound2.v ([arrow],
    [graham]) and busycoq's TM.v only.

    Q9 = 1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH1RZ   (bbchallenge notation: I1 = 1RZ, the
    halt; in [tm] and in [q9_string] below I1 is undefined: None, "---").  The machine halts in state I reading a 1,
    so the halting transition 1RZ would write a 1 over a 1, and the score sigma is the number N of ones on the halted
    tape.

    The four bounds, weakest first:
      f_omega1 (f 4 (f 3 (f 2 8))) < N      (q9_score)
      f_omega1 (arrow 3 3 3) < N             (q9_score_arrow:     f_(omega+1)(3^^^3) < sigma)
      graham 64 < N                          (q9_score_graham64:  Graham's number < sigma)
      graham (arrow 3 3 3) < N               (q9_score_graham333)
    (arrow 3 3 3 <= f 4 (f 3 (f 2 8)), Q9Bound2.arrow333_le_M; the first two are not implied by the last one as
    stated, so all four are listed.)

    The halting configuration is unique (busycoq machines are deterministic) and so is its count of ones; the
    lemmas below turn the existential theorems of Q9Bound2.v into statements about every halting configuration
    reached from the blank tape. *)
From BB8 Require Import Individual92.
From Coq Require Import Lia PeanoNat List String Ascii.
From Q9 Require Import Q9Defs Q9Rules Q9AbsMath Q9AbsEpoch Q9Abstract Q9Bound2.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

(** ** The table, against the machine string (9 groups of 6 characters separated by "_"; the transition
    (state i, symbol j) is the three characters at 7 i + 3 j; "---" is undefined, i.e. None). *)
Definition p_sym (c : ascii) : option Sym :=
  if Ascii.eqb c "0"%char then Some S0 else if Ascii.eqb c "1"%char then Some S1 else None.
Definition p_dir (c : ascii) : option dir :=
  if Ascii.eqb c "L"%char then Some L else if Ascii.eqb c "R"%char then Some R else None.
Definition p_st (c : ascii) : option Q :=
  match c with
  | "A"%char => Some A | "B"%char => Some B | "C"%char => Some C | "D"%char => Some D | "E"%char => Some E
  | "F"%char => Some F | "G"%char => Some G | "H"%char => Some H | "I"%char => Some I | _ => None
  end.
Definition st_idx (q : Q) : nat :=
  match q with A => 0 | B => 1 | C => 2 | D => 3 | E => 4 | F => 5 | G => 6 | H => 7 | I => 8 end.
Definition sym_idx (s : Sym) : nat := match s with S0 => 0 | S1 => 1 end.

Definition parse_slot (str : string) (i j : nat) : option (Sym * dir * Q) :=
  let k := 7 * i + 3 * j in
  match String.get k str, String.get (k + 1) str, String.get (k + 2) str with
  | Some a, Some b, Some c =>
    match p_sym a, p_dir b, p_st c with
    | Some s, Some d, Some q => Some (s, d, q)
    | _, _, _ => None
    end
  | _, _, _ => None
  end.

Definition q9_string : string := "1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---".

Theorem q9_table : String.length q9_string = 62 /\
  forall q s, tm (q, s) = parse_slot q9_string (st_idx q) (sym_idx s).
Proof. split; [reflexivity |]. intros q s. destruct q, s; reflexivity. Qed.

(** ** Uniqueness of the halting configuration and of its count of ones *)

Lemma halted_unique : forall (M : TM) c c1 c2, c -[ M ]->* c1 -> c -[ M ]->* c2 ->
  halted M c1 -> halted M c2 -> c1 = c2.
Proof.
  intros M c c1 c2 H1. revert c2. induction H1 as [c | c c' c1 Hs H1 IH]; intros c2 H2 Hh1 Hh2.
  - inversion H2 as [| ? c'' ? Hs' H2']; subst; [reflexivity |].
    exfalso. exact (halted_no_step _ _ _ Hh1 Hs').
  - inversion H2 as [| ? c'' ? Hs' H2']; subst.
    + exfalso. exact (halted_no_step _ _ _ Hh2 Hs).
    + pose proof (step_deterministic _ _ _ _ Hs Hs') as E. subst c''. apply IH; assumption.
Qed.

Lemma zeros_count : forall L : list Sym, const S0 = L *> const S0 -> count1 L = O.
Proof.
  induction L as [| a L IH]; intro H; [reflexivity |].
  cbn [Str_app] in H.
  pose proof (f_equal (@Streams.hd Sym) H) as Ha. pose proof (f_equal (@Streams.tl Sym) H) as Ht. cbn in Ha, Ht.
  subst a. cbn [count1 sym_val]. apply IH. exact Ht.
Qed.

Lemma side_count : forall L1 L2 : list Sym, L1 *> const S0 = L2 *> const S0 -> count1 L1 = count1 L2.
Proof.
  induction L1 as [| a L1 IH]; intros L2 H.
  - symmetry. exact (zeros_count L2 H).
  - destruct L2 as [| b L2].
    + symmetry in H. exact (zeros_count (a :: L1) H).
    + cbn [Str_app] in H. injection H as Hab Ht. subst b. cbn [count1]. rewrite (IH L2 Ht). reflexivity.
Qed.

Lemma ones_unique : forall c N1 N2, ones c N1 -> ones c N2 -> N1 = N2.
Proof.
  intros c N1 N2 [q1 [L1 [R1 [s1 [E1 F1]]]]] [q2 [L2 [R2 [s2 [E2 F2]]]]].
  rewrite E1 in E2. injection E2 as Eq EL Es ER. subst.
  rewrite (side_count L1 L2 EL), (side_count R1 R2 ER). reflexivity.
Qed.

(** From one halting configuration with N' ones to every halting configuration reached from c0. *)
Lemma every_halt : forall (P : nat -> Prop),
  (exists c' N', c0 -->* c' /\ halted tm c' /\ ones c' N' /\ P N') ->
  forall c N, c0 -->* c -> halted tm c -> ones c N -> P N.
Proof.
  intros P [c' [N' [H1 [H2 [H3 HP]]]]] c N G1 G2 G3.
  pose proof (halted_unique tm c0 c c' G1 H1 G2 H2) as E. subst c'.
  rewrite (ones_unique c N N' G3 H3). exact HP.
Qed.

(** ** The results *)

Theorem q9_halts : halts tm c0.
Proof. exact (q9_halts_from_rules all_rules_ok). Qed.

(** A halting configuration is reached from the blank tape, with N ones and graham (3^^^3) < N. *)
Theorem q9_halting_config : exists c N, c0 -->* c /\ halted tm c /\ ones c N /\ graham (arrow 3 3 3) < N.
Proof. exact (q9_score_graham333_from_rules all_rules_ok). Qed.

Theorem q9_score : forall c N, c0 -->* c -> halted tm c -> ones c N ->
  f_omega1 (f 4 (f 3 (f 2 8))) < N.
Proof. exact (every_halt (fun N => f_omega1 (f 4 (f 3 (f 2 8))) < N) (q9_score2_from_rules all_rules_ok)). Qed.

Theorem q9_score_arrow : forall c N, c0 -->* c -> halted tm c -> ones c N ->
  f_omega1 (arrow 3 3 3) < N.
Proof. exact (every_halt (fun N => f_omega1 (arrow 3 3 3) < N) (q9_score_arrow_from_rules all_rules_ok)). Qed.

Theorem q9_score_graham64 : forall c N, c0 -->* c -> halted tm c -> ones c N ->
  graham 64 < N.
Proof. exact (every_halt (fun N => graham 64 < N) (q9_score_graham_from_rules all_rules_ok)). Qed.

Theorem q9_score_graham333 : forall c N, c0 -->* c -> halted tm c -> ones c N ->
  graham (arrow 3 3 3) < N.
Proof. exact (every_halt (fun N => graham (arrow 3 3 3) < N) (q9_score_graham333_from_rules all_rules_ok)). Qed.
