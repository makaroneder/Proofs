-- Copyright (C) 2026  Mikołaj Staliński <mikistal45@gmail.com>
--
-- This program is free software: you can redistribute it and/or modify
-- it under the terms of the GNU General Public License as published by
-- the Free Software Foundation, either version 3 of the License, or
-- (at your option) any later version.
--
-- This program is distributed in the hope that it will be useful,
-- but WITHOUT ANY WARRANTY; without even the implied warranty of
-- MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
-- GNU General Public License for more details.
--
-- You should have received a copy of the GNU General Public License
-- along with this program.  If not, see <https://www.gnu.org/licenses/>.

import Proofs.Magma

structure MagmaHomomorphism (A B : Type _) (MA : Magma A) (MB : Magma B) where
    func : A -> B
    preservesOperation (a b : A) : func (MA.op a b) = MB.op (func a) (func b)
instance (A B : Type _) (MA : Magma A) (MB : Magma B) :
        CoeSort (MagmaHomomorphism A B MA MB) (Type _) where
    coe _ := MA -> MB
instance (A B : Type _) (MA : Magma A) (MB : Magma B) :
        CoeFun (MagmaHomomorphism A B MA MB) CoeSort.coe where
    coe x := x.func