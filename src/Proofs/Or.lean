theorem OrSwap (a b : Prop) (or : a ∨ b) : b ∨ a :=
    match or with
        | Or.inl x => Or.inr x
        | Or.inr x => Or.inl x
theorem OrCommutativity (a b : Prop) : a ∨ b ↔ b ∨ a :=
    Iff.intro (OrSwap a b) (OrSwap b a)