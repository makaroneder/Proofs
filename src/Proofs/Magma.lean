structure Magma (T : Type _) where
    op : T -> T -> T
structure MagmaHomomorphism (A B : Type _)
    (MA : Magma A) (MB : Magma B) where
    func : A -> B
    preservesOperation (a b : A) :
        func (MA.op a b) = MB.op (func a) (func b)