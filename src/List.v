Require Import NaturalNumber.

Inductive List (X : Type) : Type :=
    | empty : List X
    | append : X -> List X -> List X
.
Fixpoint Length (X : Type) (list : List X) : NaturalNumber :=
    match list with
        | empty _ => zero
        | append _ _ other => succ (Length X other)
    end
.
Fixpoint At (X : Type) (list : List X) (n : NaturalNumber) (default : X) : X :=
    match list with
        | empty _ => default
        | append _ x other => match n with
            | zero => x
            | succ m => At X other m default
        end
    end
.
Fixpoint AppendList (X : Type) (a b : List X) : List X :=
    match a with
        | empty _ => b
        | append _ x other => append X x (AppendList X other b)
    end
.
Fixpoint Map (X : Type) (Y : Type) (f : X -> Y) (list : List X) : List Y :=
    match list with
        | empty _ => empty Y
        | append _ x other => append Y (f x) (Map X Y f other)
    end
.
Fixpoint Foldl (X : Type) (Y : Type) (f : Y -> X -> Y) (y : Y) (list : List X) : Y :=
    match list with
        | empty _ => y
        | append _ x other => Foldl X Y f (f y x) other
    end
.
Fixpoint Foldr (X : Type) (Y : Type) (f : X -> Y -> Y) (y : Y) (list : List X) : Y :=
    match list with
        | empty _ => y
        | append _ x other => f x (Foldr X Y f y other)
    end
.
(*
Definition MapIsFoldrFunc (X : Type) (Y : Type) (f : X -> Y) (x : X) (list : List Y) : List Y :=
    append Y (f x) list
.
Theorem MapIsFoldr : forall (X : Type) (Y : Type) (f : X -> Y) (list : List X),
    Map X Y f list = Foldr X (List Y) (MapIsFoldrFunc X Y f) (empty Y) list.
Proof.
TODO:
Qed.
*)