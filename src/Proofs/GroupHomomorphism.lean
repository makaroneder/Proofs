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

import Proofs.Group
import Proofs.MagmaHomomorphism

abbrev GroupHomomorphism (A B : Type _) (GA : Group A) (GB : Group B) := MagmaHomomorphism A B GA GB
theorem GroupHomomorphismPreservesIdentity (A B : Type _) (GA : Group A) (GB : Group B) (h : GroupHomomorphism A B GA GB) : h GA.id = GB.id := by
    have x := GA.id
    have p1 := Eq.refl (GB.op (h x) GB.id)
    have p2 := Eq.trans p1 (GB.rightId (h x))
    have p3 := Eq.trans p2 (congrArg h (Eq.symm (GA.rightId x)))
    have p4 := Eq.trans p3 (h.preservesOperation x GA.id)
    have p5 := GroupLeftCancellativity B GB (h x) GB.id (h GA.id) p4
    exact Eq.symm p5
theorem GroupHomomorphismPreservesInverse (A B : Type _) (GA : Group A) (GB : Group B) (h : GroupHomomorphism A B GA GB) (a : A) : h (GA.inv a) = GB.inv (h a) := by
    have p1 := Eq.symm (GroupHomomorphismPreservesIdentity A B GA GB h)
    have p2 := congrArg h (Eq.symm (GA.rightInv a))
    have p3 := Eq.trans p1 p2
    have p4 := h.preservesOperation a (GA.inv a)
    have p5 := Eq.trans p3 p4
    have p6 := GB.rightInv (h a)
    have p7 := Eq.trans p6 p5
    have p8 := GroupLeftCancellativity B GB (h a) (GB.inv (h a)) (h (GA.inv a)) p7
    exact Eq.symm p8