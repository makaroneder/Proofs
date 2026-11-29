theorem AndSwap (a b : Prop) (and : a ∧ b) : b ∧ a :=
    And.intro and.right and.left
theorem AndCommutativity (a b : Prop) : a ∧ b ↔ b ∧ a :=
    Iff.intro (AndSwap a b) (AndSwap b a)
theorem AndAssociativity (a b c : Prop) : a ∧ (b ∧ c) ↔ (a ∧ b) ∧ c :=
    Iff.intro (
        fun and : a ∧ (b ∧ c) =>
            And.intro (And.intro and.left and.right.left) and.right.right
    ) (
        fun and : (a ∧ b) ∧ c =>
            And.intro and.left.left (And.intro and.left.right and.right)
    )