import PrismBData

/-! The two prism layers, projected four-point orbits, and exact pair counts. -/
namespace ConwayPrism.BCover

abbrev Pair := Nat × Nat

def color (i : Nat) : Nat :=
  (if i < 18 then [0,0,1,2,2,1] else [2,2,1,0,0,1])[i%6]?.getD 0

def edge (i j : Nat) : Bool :=
  decide ((i/18=j/18 ∧ ((i+1)%18=j%18 ∨ (j+1)%18=i%18)) ∨
    (i%18=j%18 ∧ i/18≠j/18))

def quota (i j : Nat) : Nat :=
  (if edge i j then 1 else 2) - (if color i = color j then 1 else 0) -
    ((List.range 36).countP fun k => edge i k && edge j k)

def pairs (c : Nat) : List Pair := (List.range 36).flatMap fun i =>
  ((List.range 36).filter (fun j => i < j && color i == c && color j == c && !(edge i j))).map (i, ·)

/-- The first three maps turn both layers by 0, 6, 12 columns. The next three also reflect j to 1-j. -/
def move (g i : Nat) : Nat := 18*(i/18) + ((if g < 3 then i%18 else 19-i%18) + 6*(g%3))%18
def sortedPair (a b : Nat) : Pair := (min a b, max a b)
def pairOrbit (p : Pair) : List Pair :=
  ((List.range 6).map fun g => sortedPair (move g p.1) (move g p.2)).eraseDups

def quadOrbit (p b : Pair) : List Nat := ((List.range 6).map fun g =>
  (1 <<< move g p.1) ||| (1 <<< move g p.2) ||| (1 <<< move g b.1) ||| (1 <<< move g b.2)).eraseDups

def targetPairs : List Pair := [(3,9),(3,10),(3,15),(3,16),(3,18),(3,19),(3,24),(3,25),(3,30),(3,31),(4,9),(4,10),(4,15),(4,16),(4,18),(4,19),(4,24),(4,25),(4,30),(4,31),(9,15),(9,16),(9,18),(9,19),(9,24),(9,25),(9,30),(9,31),(10,15),(10,16),(10,18),(10,19),(10,24),(10,25),(10,30),(10,31),(15,18),(15,19),(15,24),(15,25),(15,30),(15,31),(16,18),(16,19),(16,24),(16,25),(16,30),(16,31),(18,24),(18,25),(18,30),(18,31),(19,24),(19,25),(19,30),(19,31),(24,30),(24,31),(25,30),(25,31)]

def orbitOf (id : Nat) : List Nat := quadOrbit sources[id/60]! targetPairs[id%60]!

def pack : List Nat → Digits
  | [] => ⟨0,0⟩
  | n :: ns =>
    let t := pack ns
    ⟨2*t.one + (decide (1≤n)).toNat, 2*t.two + (decide (2≤n)).toNat⟩

def pointCounts (rows : List Nat) (p : Pair) : Nat :=
  rows.countP fun r => r.testBit p.1 && r.testBit p.2

def demands : List Nat := coordinates.map fun p => quota p.1 p.2

def capTable : List Nat := [0,2,2,1,1,2,2,1,2,1,1,0,1,1,2,2,1,1,2,2,1,1,0,1,1,1,1,1,1,0,1,1,2,2,1,1,2,2,0,2,2,1,1,2,2,1,2,1,0,1,1,1]

def realGroup (k : Nat) : List Item := (targetPairs.zipIdx).filterMap fun (target,j) =>
  let rows := quadOrbit sources[k]! target
  let counts := coordinates.map (pointCounts rows)
  if (counts.zip capTable).all (fun (a,b) => a ≤ b) then
    some ⟨60*k+j,pack counts⟩
  else none

def realGroups := (List.range sources.length).map realGroup
def layout (codes : List Nat) : List Nat := codes.flatMap orbitOf
def observe (use : Nat → Bool) (rows : List Nat) (i : Nat) : Nat :=
  (rows.filter use).countP fun m => m.testBit i
def targetAt (n : Nat) := if n < 36 && color n != 1 then quota n 2 else 0

/-- Check all 276 labeled pair counts directly, beyond the 52 equations used in the search. -/
def checkProjection (rows : List Nat) : Bool :=
  rows.length == 60 && rows.eraseDups.length == 60 &&
  (List.range 36).all fun i => (List.range 36).all fun j =>
    if i < j && color i != 1 && color j != 1 then pointCounts rows (i,j) == quota i j else true


end ConwayPrism.BCover
