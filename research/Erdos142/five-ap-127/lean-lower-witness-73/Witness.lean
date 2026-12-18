import Lean
namespace ErdosWitness

def points : List Nat := [0, 2, 3, 4, 5, 7, 8, 9, 10, 16, 17, 19, 20, 22, 24, 25, 26, 27, 29, 30, 37, 38, 39, 43, 45, 48, 53, 55, 57, 59, 60, 62, 63, 64, 67, 68, 69, 72, 73, 74, 75, 78, 80, 82, 84, 85, 87, 88, 89, 92, 93, 94, 95, 97, 98, 99, 100, 103, 107, 109, 110, 112, 113, 114, 115, 117, 118, 119, 120, 122, 123, 124, 125]
def bits : Nat := 82325988656142196171948025993947187133

def member (i : Nat) : Bool := bits.testBit i

theorem witness_size : points.length = 73 := by decide
theorem witness_unique : points.Nodup := by decide
theorem witness_range : ∀ i ∈ points, i < 126 := by
  have h : points.all (fun i => decide (i < 126)) = true := by decide
  intro i hi
  have q := List.all_eq_true.mp h i hi
  exact of_decide_eq_true q

set_option maxHeartbeats 6000000 in
theorem encoding_exact : ∀ i : Fin 127, member i.val = decide (i.val ∈ points) := by
  decide +kernel

def ap (a d : Nat) : Bool :=
  member a && member (a+d) && member (a+2*d) && member (a+3*d) && member (a+4*d)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem finite_check : ∀ a : Fin 127, ∀ d : Fin 32,
    d.val > 0 → a.val + 4*d.val < 127 → ap a.val d.val = false := by
  decide +kernel

theorem no_five_ap (a d : Nat) (hd : 0 < d)
    (h0 : a ∈ points) (h1 : a+d ∈ points) (h2 : a+2*d ∈ points)
    (h3 : a+3*d ∈ points) (h4 : a+4*d ∈ points) : False := by
  have he := witness_range (a+4*d) h4
  have ha : a < 127 := by omega
  have hb : d < 32 := by omega
  have stopped := finite_check ⟨a,ha⟩ ⟨d,hb⟩ hd (by change a + 4*d < 127; omega)
  have found : ap a d = true := by
    have e0 := encoding_exact ⟨a,ha⟩
    have e1 := encoding_exact ⟨a+d,by omega⟩
    have e2 := encoding_exact ⟨a+2*d,by omega⟩
    have e3 := encoding_exact ⟨a+3*d,by omega⟩
    have e4 := encoding_exact ⟨a+4*d,by omega⟩
    simp only at e0 e1 e2 e3 e4
    simp [ap, e0, e1, e2, e3, e4, h0, h1, h2, h3, h4]
  exact Bool.false_ne_true (stopped.symm.trans found)

theorem witness_exists : ∃ S : List Nat, S.Nodup ∧ S.length = 73 ∧
    (∀ i ∈ S, i < 126) ∧
    ∀ a d : Nat, 0 < d → a ∈ S → a+d ∈ S → a+2*d ∈ S → a+3*d ∈ S →
      a+4*d ∈ S → False :=
  ⟨points, witness_unique, witness_size, witness_range, no_five_ap⟩

#print axioms witness_size
#print axioms witness_unique
#print axioms witness_range
#print axioms encoding_exact
#print axioms finite_check
#print axioms no_five_ap
#print axioms witness_exists
end ErdosWitness
