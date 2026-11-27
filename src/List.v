Require Import NaturalNumber.
Require Import Composition.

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
(* Theorem MapDistributesOverComposition : forall (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C) (list : List A),
    Composition (List A) (List B) (List C) (Map A B f) (Map B C g) list = Map A C (Composition A B C f g) list
.
Proof.
    intro A.
    intro B.
    intro C.
    intro f.
    intro g.
    intro list.
Qed. *)