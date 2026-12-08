import Proofs.Magma

structure MagmaHomomorphism (A B : Type _) (MA : Magma A) (MB : Magma B) where
    func : A -> B
    preservesOperation (a b : A) : func (MA.op a b) = MB.op (func a) (func b)
instance (A B : Type _) (MA : Magma A) (MB : Magma B) :
        CoeSort (MagmaHomomorphism A B MA MB) (Type _) where
    coe _ := MA -> MB
instance (A B : Type _) (MA : Magma A) (MB : Magma B) :
        CoeFun (MagmaHomomorphism A B MA MB) CoeSort.coe where
    coe x := x.func