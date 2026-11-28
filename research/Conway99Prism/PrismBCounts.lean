import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! Exact cover with integer quotas zero, one or two.
The two bit masks record the coordinates requiring at least one and two units. -/

namespace ConwayPrism.BCover

structure Digits where
  one : Nat
  two : Nat
  deriving DecidableEq, Repr

structure Item where
  id : Nat
  cost : Digits
  deriving DecidableEq, Repr

def Digits.atBit (a : Digits) (i : Nat) : Nat :=
  (a.one.testBit i).toNat + (a.two.testBit i).toNat

def Digits.Valid (a : Digits) : Prop :=
  ∀ i, a.two.testBit i = true → a.one.testBit i = true

theorem valid_of_mask {a : Digits} (h : a.two &&& a.one = a.two) : a.Valid := by
  intro i hi
  have hh := congrArg (fun n : Nat => n.testBit i) h
  simpa [hi] using hh

def fits (o r : Digits) : Bool :=
  (o.one &&& r.one == o.one) && (o.two &&& r.two == o.two)

def drop (o r : Digits) : Digits :=
  ⟨r.one ^^^ (o.two ||| (o.one ^^^ (o.one &&& r.two))), r.two ^^^ (r.two &&& o.one)⟩

private theorem fit_of_le {o r : Digits} (ho : o.Valid) (hr : r.Valid)
    (le : ∀ i, o.atBit i ≤ r.atBit i) : fits o r = true := by
  have calcBits (i : Nat) :
      (o.one.testBit i && r.one.testBit i) = o.one.testBit i ∧
      (o.two.testBit i && r.two.testBit i) = o.two.testBit i := by
    have h := le i
    have a := ho i
    have b := hr i
    cases h₁ : o.one.testBit i <;> cases h₂ : o.two.testBit i <;>
      cases h₃ : r.one.testBit i <;> cases h₄ : r.two.testBit i <;>
      simp_all [Digits.atBit]
  have a : o.one &&& r.one = o.one := Nat.eq_of_testBit_eq fun i => by
    simpa using (calcBits i).1
  have b : o.two &&& r.two = o.two := Nat.eq_of_testBit_eq fun i => by
    simpa using (calcBits i).2
  simp [fits,a,b]

private theorem drop_bits {o r : Digits} (ho : o.Valid) (hr : r.Valid)
    (le : ∀ i, o.atBit i ≤ r.atBit i) (i : Nat) :
    (o.atBit i + (drop o r).atBit i = r.atBit i) ∧
    ((drop o r).two.testBit i = true → (drop o r).one.testBit i = true) := by
  have h := le i
  have a := ho i
  have b := hr i
  cases h₁ : o.one.testBit i <;> cases h₂ : o.two.testBit i <;>
    cases h₃ : r.one.testBit i <;> cases h₄ : r.two.testBit i <;>
    simp_all [Digits.atBit,drop]

structure Stage where
  choices : List Item
  reach : Nat
  deriving DecidableEq, Repr

def choiceBits (xs : List Item) : Nat :=
  xs.foldr (fun x v => x.cost.one ||| v) 0

def prepare : List (List Item) → List Stage
  | [] => []
  | xs :: tail =>
    let rest := prepare tail
    ⟨xs, choiceBits xs ||| ((rest.head?.map Stage.reach).getD 0)⟩ :: rest

def solutions : List Stage → Digits → List (List Nat)
  | [], r => if r.one == 0 && r.two == 0 then [[]] else []
  | g :: rest, r =>
    if r.one &&& g.reach != r.one then [] else
    g.choices.flatMap fun o =>
      if fits o.cost r then (solutions rest (drop o.cost r)).map (o.id :: ·) else []

def frontier : List Stage → Digits → List (List Nat × Digits)
  | [], r => [([], r)]
  | g :: rest, r =>
    if r.one &&& g.reach != r.one then [] else
    g.choices.flatMap fun o =>
      if fits o.cost r then (frontier rest (drop o.cost r)).map (fun p => (o.id :: p.1,p.2)) else []

theorem solutions_split (front tail : List Stage) (r : Digits) :
    solutions (front ++ tail) r = (frontier front r).flatMap fun p =>
      (solutions tail p.2).map (p.1 ++ ·) := by
  induction front generalizing r with
  | nil => simp [frontier]
  | cons g rest ih =>
    simp only [List.cons_append,solutions,frontier]
    split
    · simp
    · rw [List.flatMap_assoc]
      congr 1
      funext o
      split
      · simp only [ih,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
        rfl
      · simp

def Fills (rows : List Item) (r : Digits) : Prop :=
  ∀ i, (rows.map fun o => o.cost.atBit i).sum = r.atBit i

def Legal (rows : List Item) (groups : List (List Item)) : Prop :=
  List.Forall₂ (fun o group => o ∈ group) rows groups

theorem legal_mem {rows : List Item} {groups : List (List Item)} (hl : Legal rows groups)
    {o : Item} (hm : o ∈ rows) : o ∈ groups.flatten := by
  induction hl with
  | nil => simp at hm
  | cons h _ ih =>
    rcases List.mem_cons.mp hm with rfl|ht
    · simp [h]
    · simp [ih ht]

private theorem choice_reaches {o : Item} {xs : List Item} (h : o ∈ xs) {i : Nat}
    (ht : o.cost.one.testBit i = true) : (choiceBits xs).testBit i = true := by
  induction xs with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with he|h
    · subst a; simp [choiceBits,ht]
    · have t := ih h; simpa [choiceBits] using Or.inr (a := a.cost.one.testBit i = true) t

private theorem reaches {rows : List Item} {groups : List (List Item)} (hl : Legal rows groups)
    {o : Item} (hm : o ∈ rows) {i : Nat} (hbit : o.cost.one.testBit i = true) :
    (((prepare groups).head?.map Stage.reach).getD 0).testBit i = true := by
  induction hl with
  | nil => simp at hm
  | @cons a grp tail rest ha hl ih =>
    rw [prepare]
    simp only [List.head?_cons,Option.map_some,Option.getD_some,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hm with rfl|ht
    · exact Or.inl (choice_reaches ha hbit)
    · exact Or.inr (ih ht)

private theorem find_one {rows : List Item} {i : Nat}
    (valid : ∀ o ∈ rows, o.cost.Valid)
    (pos : 0 < (rows.map fun o => o.cost.atBit i).sum) :
    ∃ o ∈ rows, o.cost.one.testBit i = true := by
  induction rows with
  | nil => simp at pos
  | cons a tail ih =>
    by_cases h : a.cost.one.testBit i = true
    · exact ⟨a,by simp,h⟩
    · have hh := valid a (by simp) i
      have hz : a.cost.atBit i = 0 := by
        cases h₁ : a.cost.one.testBit i <;> cases h₂ : a.cost.two.testBit i <;>
          simp_all [Digits.atBit]
      have hp : 0 < (tail.map fun o => o.cost.atBit i).sum := by simpa [hz] using pos
      obtain ⟨v,hv,hb⟩ := ih (fun o ho => valid o (by simp [ho])) hp
      exact ⟨v,by simp [hv],hb⟩

/-- Every list choosing one item per stage and meeting all quotas occurs in the output. -/
theorem complete {rows : List Item} {groups : List (List Item)} (legal : Legal rows groups)
    {r : Digits} (vr : r.Valid) (vo : ∀ o ∈ rows, o.cost.Valid) (fill : Fills rows r) :
    rows.map Item.id ∈ solutions (prepare groups) r := by
  induction legal generalizing r with
  | nil =>
    have hz (i : Nat) := (fill i).symm
    have both (i : Nat) : r.one.testBit i = false ∧ r.two.testBit i = false := by
      have h := hz i
      cases h₁ : r.one.testBit i <;> cases h₂ : r.two.testBit i <;> simp_all [Digits.atBit]
    have one : r.one = 0 := Nat.eq_of_testBit_eq fun i => by simpa using (both i).1
    have two : r.two = 0 := Nat.eq_of_testBit_eq fun i => by simpa using (both i).2
    simp [solutions,prepare,one,two]
  | @cons a group tail rest ha hl ih =>
    have va := vo a (by simp)
    have le (i : Nat) : a.cost.atBit i ≤ r.atBit i := by
      have h := fill i
      simp at h
      omega
    have reach : r.one &&& (choiceBits group ||| (((prepare rest).head?.map Stage.reach).getD 0)) = r.one := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      cases hr : r.one.testBit i with
      | false => simp
      | true =>
        have pos : 0 < ((a::tail).map fun o => o.cost.atBit i).sum := by
          rw [fill i]; simp [Digits.atBit,hr]
        obtain ⟨v,hv,hbit⟩ := find_one vo pos
        have := reaches (List.Forall₂.cons ha hl) hv hbit
        simpa [prepare] using this
    have vd : (drop a.cost r).Valid := fun i => (drop_bits va vr le i).2
    have fd : Fills tail (drop a.cost r) := by
      intro i
      have h := fill i
      have d := (drop_bits va vr le i).1
      simp at h
      omega
    have hmem := ih vd (fun o ho => vo o (by simp [ho])) fd
    simp only [prepare,solutions,reach,bne_self_eq_false,Bool.false_eq_true,if_false,List.map_cons,List.mem_flatMap]
    exact ⟨a,ha,by simpa [fit_of_le va vr le] using List.mem_map_of_mem (f := (a.id :: ·)) hmem⟩

end ConwayPrism.BCover

