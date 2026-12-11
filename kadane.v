From Stdlib Require Import ZArith Lia List. 
Import ListNotations.
Open Scope Z_scope.

(* Definições  *)

(* soma recursiva dos elementos de uma lista *)
Fixpoint soma_lista (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => x + soma_lista xs
  end.

(* l1 é prefixo de l2 *)
(* regras de construção *)
Inductive eh_prefixo : list Z -> list Z -> Prop :=
  | pref_vazio : forall l, eh_prefixo [] l
  | pref_cons  : forall x p l, eh_prefixo p l -> eh_prefixo (x :: p) (x :: l).

(* l1 é subvetor de l2*)
Inductive eh_subvetor : list Z -> list Z -> Prop :=
  | sub_aqui : forall p l, eh_prefixo p l -> eh_subvetor p l
  | sub_pula : forall s x l, eh_subvetor s l -> eh_subvetor s (x :: l).

(* para todo p, se p é prefixo de uma lista l, a soma dos elementos de 
p é menor ou igual a m (cota superior). *)
(* existe pelomenos um p, tal que p é prefixo de l e a soma dos elementos de p
 é exatamente m. (atingível) *)
Definition eh_prefixo_maximo (l : list Z) (m : Z) : Prop :=
  (forall p, eh_prefixo p l -> soma_lista p <= m) /\
  (exists p, eh_prefixo p l /\ soma_lista p = m).

(* pra todo s, se s é um subvetor de l, então a soma dos elementos
de s é no máximo m *)
(* existe um subvetor s de l cuja soma é exatamente m *)
Definition eh_soma_maxima (l : list Z) (m : Z) : Prop :=
  (forall s, eh_subvetor s l -> soma_lista s <= m) /\
  (exists s, eh_subvetor s l /\ soma_lista s = m).

(* Algoritmos (Força Bruta e DP) *)

(* maior prefixo de uma lista *)

Fixpoint maior_prefixo (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => Z.max 0 (x + maior_prefixo xs)
  end.

(* soma máxima de subvetor (quadrático) *)
Fixpoint kadane_forca_bruta (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => Z.max (maior_prefixo (x :: xs)) (kadane_forca_bruta xs)
  end.

(* soma máxima de subvetor (linear/kadane dp) *)
Definition kadane_passo (x : Z) (dp : Z * Z) : Z * Z :=
  let '(dp0, dp1) := dp in
  let dp1' := Z.max 0 (x + dp1) in
  (Z.max dp0 dp1', dp1').

(* fold right aplica transformação de passo *)
Definition kadane_dp (l : list Z) : Z :=
  fst (fold_right kadane_passo (0, 0) l).

(* para qualquer lista l, rodar o fold_right 
com kadane_passo partindo de (0, 0) produz exatamente o 
par (kadane_forca_bruta l, maior_prefixo l) *)
Lemma kadane_invariante : forall l,
  fold_right kadane_passo (0, 0) l = (kadane_forca_bruta l, maior_prefixo l).
Proof.
  induction l as [| x xs IH].
  - reflexivity.
  - simpl. rewrite IH. unfold kadane_passo. simpl.
    rewrite (Z.max_comm (kadane_forca_bruta xs) (Z.max 0 (x + maior_prefixo xs))).
    reflexivity.
Qed.    
(*  *)

(* para qualquer lista l, o número retornado por 
maior_prefixo l satisfaz a definição de ser o o prefixo máximo de l *)
Lemma maior_prefixo_correto : forall l, eh_prefixo_maximo l (maior_prefixo l).
Proof.
  induction l as [| x xs IH].
  - split.
    + intros p Hp. inversion Hp; subst; simpl; apply Z.le_refl.
    + exists []. split; [apply pref_vazio | reflexivity].
  - destruct IH as [Hcota [q [Hq Hsoma]]].
    simpl. split.
    + intros p Hp. inversion Hp as [l' | y p' l' Hp']; subst; simpl.
      * apply Z.le_max_l.
      * specialize (Hcota p' Hp').
        assert (Hsum : x + soma_lista p' <= x + maior_prefixo xs) by lia.
        apply Z.le_trans with (x + maior_prefixo xs); [exact Hsum | apply Z.le_max_r].
    + destruct (Z_le_gt_dec (x + maior_prefixo xs) 0) as [Hneg | Hpos].
      * exists []. split; [apply pref_vazio | simpl; symmetry; apply Z.max_l; exact Hneg].
      * exists (x :: q). split.
        -- apply pref_cons; exact Hq.
        -- simpl. rewrite Hsoma. symmetry. apply Z.max_r. lia.
Qed.

(* para qualquer lista l, o valor retornado por kadane_forca_bruta l satisfaz a definição
eh_soma_maxima (ninguém passa dele, e algum subvetor atinge esse valor) *)
Lemma kadane_forca_bruta_correto : forall l, eh_soma_maxima l (kadane_forca_bruta l).
Proof.
  induction l as [| x xs IH].
  - split.
    + intros s Hs. inversion Hs as [p l' Hp | s' y l' Hs']; subst.
      inversion Hp; subst; simpl; apply Z.le_refl.
    + exists []. split; [apply sub_aqui; apply pref_vazio | reflexivity].
  - destruct IH as [Hcota [t [Ht Htsoma]]].
    destruct (maior_prefixo_correto (x :: xs)) as [Pcota [p [Hp Hpsoma]]].
    simpl. split.
    + intros s Hs. inversion Hs as [s0 l0 Hpre | s0 y l0 Hsub]; subst.
      * specialize (Pcota s Hpre).
        apply Z.le_trans with (maior_prefixo (x :: xs)); [exact Pcota | apply Z.le_max_l].
      * specialize (Hcota s Hsub).
        apply Z.le_trans with (kadane_forca_bruta xs); [exact Hcota | apply Z.le_max_r].
    + destruct (Z_le_gt_dec (maior_prefixo (x :: xs)) (kadane_forca_bruta xs)) as [Hcauda | Hcabeca].
      * exists t. split.
        -- apply sub_pula; exact Ht.
        -- rewrite Htsoma. symmetry. apply Z.max_r. exact Hcauda.
      * exists p. split.
        -- apply sub_aqui; exact Hp.
        -- rewrite Hpsoma. symmetry. apply Z.max_l. lia.
Qed.

(* para qualquer lista l, o resultado de kadane_dp l é idêntico
ao de kadane_forca_bruta l *)
Theorem kadane_dp_igual_forca_bruta : forall l,
  kadane_dp l = kadane_forca_bruta l.
Proof.
  intros l. unfold kadane_dp. rewrite kadane_invariante. reflexivity.
Qed.

(* Para qualquer lista l, o resultado de kadane_dp l satisfaz a 
especificação de eh_soma_maxima
OU SEJA
qualquer subvetor de l tem soma no máximo m
e existe algum subvetor de l cuja soma é exatamente m
 *)
Theorem kadane_dp_correto : forall l,
  eh_soma_maxima l (kadane_dp l).
Proof.
  intros l. rewrite kadane_dp_igual_forca_bruta. apply kadane_forca_bruta_correto.
Qed.