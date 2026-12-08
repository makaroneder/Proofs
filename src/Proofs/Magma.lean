structure Magma (T : Type _) where
    op : T -> T -> T
instance (T : Type _) : CoeSort (Magma T) (Type _) where
    coe _ := T