/-! Module doc with /- a nested block -/ inside, and `--` text. -/
def a : Nat := 1 -- a line comment with /- an opener
/-- A doc comment
  /- nested /- deeper -/ still comment -/ -/
def b : String := "text -- not a comment /- nor this -/ end"
/- plain block /- nested -/ done -/ def c : Char := '-' -- trailing
def d : String := "escaped \" quote -- still string"   /- c1 -/ def e := 'x'
def f' (h' : Nat) : Nat := h'   -- primes in names
def g : String := r#"raw "-- not a comment" /- either"#
def h : Char := '\''
