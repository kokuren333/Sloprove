namespace Max8

abbrev Window := Fin 8 → Int

inductive Tree where
  | slot (i : Fin 8)
  | join (left right : Tree)

def Tree.eval (w : Window) : Tree → Int
  | .slot i => w i
  | .join l r => max (l.eval w) (r.eval w)

open Tree in
def reference : Tree :=
  join (join (join (join (join (join (join
    (slot 0) (slot 1)) (slot 2)) (slot 3)) (slot 4)) (slot 5)) (slot 6)) (slot 7)

open Tree in
def balanced : Tree :=
  join (join (join (slot 0) (slot 1)) (join (slot 2) (slot 3)))
       (join (join (slot 4) (slot 5)) (join (slot 6) (slot 7)))

-- Dependencies of lane zero after combining halves, neighbours, then pairs.
open Tree in
def sse2 : Tree :=
  join (join (join (slot 0) (slot 4)) (join (slot 1) (slot 5)))
       (join (join (slot 2) (slot 6)) (join (slot 3) (slot 7)))

end Max8
