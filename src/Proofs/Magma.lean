structure Magma where
    T : Type _
    op : T -> T -> T
instance : CoeSort Magma (Type _) where
    coe x := x.T