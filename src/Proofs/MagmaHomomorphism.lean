import Proofs.Magma

structure MagmaHomomorphism (A B : Magma) where
    func : A -> B
    preservesOperation (a b : A) : func (A.op a b) = B.op (func a) (func b)
instance (A B : Magma) : CoeSort (MagmaHomomorphism A B) (Type _) where
    coe _ := A -> B
instance (A B : Magma) : CoeFun (MagmaHomomorphism A B) CoeSort.coe where
    coe x := x.func