Definition Composition (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C) : A -> C :=
    fun a : A => g (f a)
.