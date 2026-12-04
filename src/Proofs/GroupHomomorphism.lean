import Proofs.Group
import Proofs.MagmaHomomorphism

abbrev GroupHomomorphism (A B : Group) := MagmaHomomorphism A B
theorem GroupHomomorphismPreservesIdentity (A B : Group) (h : GroupHomomorphism A B) : h A.id = B.id := by
    have x := A.id
    have p1 := Eq.refl (B.op (h x) B.id)
    have p2 := Eq.trans p1 (B.rightId (h x))
    have p3 := Eq.trans p2 (congrArg h (Eq.symm (A.rightId x)))
    have p4 := Eq.trans p3 (h.preservesOperation x A.id)
    have p5 := GroupLeftCancellativity B (h x) B.id (h A.id) p4
    exact Eq.symm p5
theorem GroupHomomorphismPreservesInverse (A B : Group) (h : GroupHomomorphism A B) (a : A) : h (A.inv a) = B.inv (h a) := by
    have p1 := Eq.symm (GroupHomomorphismPreservesIdentity A B h)
    have p2 := congrArg h (Eq.symm (A.rightInv a))
    have p3 := Eq.trans p1 p2
    have p4 := h.preservesOperation a (A.inv a)
    have p5 := Eq.trans p3 p4
    have p6 := B.rightInv (h a)
    have p7 := Eq.trans p6 p5
    have p8 := GroupLeftCancellativity B (h a) (B.inv (h a)) (h (A.inv a)) p7
    exact Eq.symm p8