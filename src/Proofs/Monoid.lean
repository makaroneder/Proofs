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

structure Monoid (T : Type _) extends Magma T where
    id : T
    assoc (a b c : T) : op a (op b c) = op (op a b) c
    leftId (a : T) : op id a = a
    rightId (a : T) : op a id = a
instance (T : Type _) : CoeSort (Monoid T) (Type _) where
    coe _ := T
instance (T : Type _) : Coe (Monoid T) (Magma T) where
    coe x := x.toMagma