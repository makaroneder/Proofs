import Proofs.Group

structure Ring (T : Type _) where
    add : Group T
    mul : Monoid T
    addComm (a b : T) : add.op a b = add.op b a
    leftDist (a b c : T) : mul.op a (add.op b c) = add.op (mul.op a b) (mul.op a c)
    rightDist (a b c : T) : mul.op (add.op a b) c = add.op (mul.op a c) (mul.op b c)