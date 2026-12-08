import Proofs.Ring

structure CommutativeRing (T : Type _) extends Ring T where
    mulComm (a b : T) : mul.op a b = mul.op b a