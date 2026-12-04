import Proofs.Magma

structure Group extends Magma where
    id : T
    inv : T -> T
    assoc (a b c : T) : op a (op b c) = op (op a b) c
    leftId (a : T) : op id a = a
    rightId (a : T) : op a id = a
    leftInv (a : T) : op (inv a) a = id
    rightInv (a : T) : op a (inv a) = id
instance : CoeSort Group (Type _) where
    coe x := x.T
instance : CoeOut Group Magma where
  coe := Group.toMagma
theorem GroupLeftCancellativity (G : Group) (a b c : G) (eq : G.op a b = G.op a c) : b = c := by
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
theorem GroupRightCancellativity (G : Group) (a b c : G) (eq : G.op a b = G.op c b) : a = c := by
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