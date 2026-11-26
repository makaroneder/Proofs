Inductive NaturalNumber :=
    | zero : NaturalNumber
    | succ : NaturalNumber -> NaturalNumber
.
Fixpoint Add (a b : NaturalNumber) : NaturalNumber :=
    match a with
        | zero => b
        | succ c => succ (Add c b)
    end
.
Inductive Even : NaturalNumber -> Prop :=
    | ZeroIsEven : Even zero
    | SuccOddIsEven n : Odd n -> Even (succ n)
with Odd : NaturalNumber -> Prop :=
    | OneIsOdd : Odd (succ zero)
    | SuccEvenIsOdd n : Even n -> Odd (succ n)
.