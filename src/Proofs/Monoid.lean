import Proofs.Magma

structure Monoid (T : Type _) extends Magma T where
    id : T
    assoc (a b c : T) : op a (op b c) = op (op a b) c
    leftId (a : T) : op id a = a
    rightId (a : T) : op a id = a
instance (T : Type _) : CoeSort (Monoid T) (Type _) where
    coe _ := T
instance (T : Type _) : Coe (Monoid T) (Magma T) where
    coe x := x.toMagma