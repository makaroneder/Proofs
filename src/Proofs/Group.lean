import Proofs.Magma

structure Group (T : Type _) extends Magma T where
    id : T
    inv : T -> T
    assoc (a : T) (b : T) (c : T) : op a (op b c) = op (op a b) c
    leftId (a : T) : op id a = a
    rightId (a : T) : op a id = a
    leftInv (a : T) : op (inv a) a = id
    rightInv (a : T) : op a (inv a) = id
theorem GroupLeftCancellativity (T : Type _) (G : Group T)
    (a b c : T) (eq : G.op a b = G.op a c) : b = c := by
    have p1 := congrArg (fun x => G.op (G.inv a) x) eq
    have l1 := G.assoc (G.inv a) a b
    have l2 := congrArg (fun x => G.op x b) (G.leftInv a)
    have l3 := Eq.trans l1 l2
    have l4 := Eq.trans l3 (G.leftId b)
    have p2 := Eq.trans (Eq.symm p1) l4
    have r1 := G.assoc (G.inv a) a c
    have r2 := congrArg (fun x => G.op x c) (G.leftInv a)
    have r3 := Eq.trans r1 r2
    have r4 := Eq.trans r3 (G.leftId c)
    exact Eq.trans (Eq.symm p2) r4
theorem GroupRightCancellativity (T : Type _) (G : Group T)
    (a b c : T) (eq : G.op a b = G.op c b) : a = c := by
    have p1 := congrArg (fun x => G.op x (G.inv b)) eq
    have l1 := Eq.symm (G.assoc a b (G.inv b))
    have l2 := congrArg (fun x => G.op a x) (G.rightInv b)
    have l3 := Eq.trans l1 l2
    have l4 := Eq.trans l3 (G.rightId a)
    have p2 := Eq.trans (Eq.symm p1) l4
    have r1 := Eq.symm (G.assoc c b (G.inv b))
    have r2 := congrArg (fun x => G.op c x) (G.rightInv b)
    have r3 := Eq.trans r1 r2
    have r4 := Eq.trans r3 (G.rightId c)
    exact Eq.trans (Eq.symm p2) r4
def GroupHomomorphism
    (A B : Type _) (GA : Group A) (GB : Group B) :=
    MagmaHomomorphism A B GA.toMagma GB.toMagma
theorem GroupHomomorphismPreservesIdentity (A B : Type _)
    (GA : Group A) (GB : Group B)
    (h : GroupHomomorphism A B GA GB) :
    h.func (GA.id) = GB.id := by
    have x := GA.id
    have p1 := Eq.refl (GB.op (h.func x) GB.id)
    have p2 := Eq.trans p1 (GB.rightId (h.func x))
    have p3 := Eq.trans p2 (congrArg h.func (Eq.symm (GA.rightId x)))
    have p4 := Eq.trans p3 (h.preservesOperation x GA.id)
    have p5 := GroupLeftCancellativity B GB (h.func x) GB.id (h.func GA.id) p4
    exact Eq.symm p5
theorem GroupHomomorphismPreservesInverse (A B : Type _)
    (GA : Group A) (GB : Group B)
    (h : GroupHomomorphism A B GA GB) (a : A) :
    h.func (GA.inv a) = GB.inv (h.func a) := by
    have p1 := Eq.symm (GroupHomomorphismPreservesIdentity A B GA GB h)
    have p2 := congrArg h.func (Eq.symm (GA.rightInv a))
    have p3 := Eq.trans p1 p2
    have p4 := h.preservesOperation a (GA.inv a)
    have p5 := Eq.trans p2 p4
    have p6 := Eq.trans p1 p5
    have p7 := GB.rightInv (h.func a)
    have p8 := Eq.trans p7 p6
    have p9 := GroupLeftCancellativity B GB (h.func a) (GB.inv (h.func a)) (h.func (GA.inv a)) p8
    exact Eq.symm p9