import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Five-term arithmetic progressions in [1,117]. Bit i represents the integer i+1. -/
namespace FiveAP117

def NoFive (s : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a ∈ s → a+d ∈ s → a+2*d ∈ s → a+3*d ∈ s → a+4*d ∈ s → False

def encode (s : Finset ℕ) : (w : ℕ) → BitVec w
  | 0 => 0
  | n+1 => (encode s n).cons (decide (n+1 ∈ s))

private def window : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => insert (n+1) (window n)

private theorem mem_window {x n : ℕ} : x ∈ window n ↔ 1 ≤ x ∧ x ≤ n := by
  induction n with
  | zero => simp [window]; omega
  | succ n ih => simp only [window, Finset.mem_insert, ih]; omega

theorem encode_bit (s : Finset ℕ) {i w : ℕ} (hi : i < w) :
    (encode s w).getLsbD i = decide (i+1 ∈ s) := by
  induction w with
  | zero => omega
  | succ n ih =>
    rw [encode, BitVec.getLsbD_cons]
    by_cases e : i = n
    · simp [e]
    · simpa [e] using ih (by omega)

private theorem encode_bit_all {s : Finset ℕ} {w : ℕ} (hs : s ⊆ Finset.Icc 1 w) (i : ℕ) :
    (encode s w).getLsbD i = decide (i+1 ∈ s) := by
  by_cases hi : i < w
  · exact encode_bit s hi
  · have hnot : i+1 ∉ s := fun hx => hi (by have := (Finset.mem_Icc.mp (hs hx)).2; omega)
    simpa [hnot] using BitVec.getLsbD_of_ge (encode s w) i (by omega)

private theorem count_window (s : Finset ℕ) (n : ℕ) :
    (encode s n).cpop.toNat = ((window n).filter (· ∈ s)).card := by
  induction n with
  | zero => simp [encode, window]
  | succ n ih =>
    have hn : n+1 ∉ window n := by simp [mem_window]
    by_cases hs : n+1 ∈ s
    · have eq : ((window (n+1)).filter (· ∈ s)) = insert (n+1) ((window n).filter (· ∈ s)) := by
        ext x
        simp only [window, Finset.mem_filter, Finset.mem_insert]
        grind
      rw [eq, Finset.card_insert_of_notMem (by simp [hn])]
      simp [encode, hs, ih, Nat.add_comm]
    · have eq : ((window (n+1)).filter (· ∈ s)) = (window n).filter (· ∈ s) := by
        ext x
        simp only [window, Finset.mem_filter, Finset.mem_insert]
        grind
      simp [eq, encode, hs, ih]

theorem count_encode {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Finset.Icc 1 n) :
    (encode s n).cpop.toNat = s.card := by
  rw [count_window]
  congr 1
  ext i
  simp only [Finset.mem_filter, mem_window]
  constructor
  · exact And.right
  · exact fun h => ⟨Finset.mem_Icc.mp (hs h), h⟩

theorem encode_diff (s t : Finset ℕ) (n : ℕ) :
    encode (s \ t) n = encode s n &&& ~~~(encode t n) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, encode_bit _ h, h, decide_true,
    Bool.true_and, Finset.mem_sdiff]
  by_cases a : i+1 ∈ s <;> by_cases b : i+1 ∈ t <;> simp [a,b]

theorem encode_subset {s t : Finset ℕ} (hst : s ⊆ t) (n : ℕ) :
    encode t n &&& encode s n = encode s n := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i h
  simp only [BitVec.getLsbD_and, encode_bit _ h]
  by_cases hs : i+1 ∈ s
  · simp [hs, hst hs]
  · simp [hs]

def lineStarts (v : BitVec 117) (d : ℕ) : BitVec 117 :=
  v &&& (v >>> d) &&& (v >>> (2*d)) &&& (v >>> (3*d)) &&& (v >>> (4*d))

def FreeBits (v : BitVec 117) : Prop := ∀ j : Fin 29, lineStarts v (j.val+1) = 0

private theorem start_bit {s : Finset ℕ} (hs : s ⊆ Finset.Icc 1 117) (i d : ℕ) :
    (lineStarts (encode s 117) d).getLsbD i = true ↔
    i+1 ∈ s ∧ (i+1)+d ∈ s ∧ (i+1)+2*d ∈ s ∧ (i+1)+3*d ∈ s ∧ (i+1)+4*d ∈ s := by
  simp only [lineStarts, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, encode_bit_all hs,
    Bool.and_eq_true, decide_eq_true_eq]
  rw [show d+i+1 = (i+1)+d by omega, show 2*d+i+1 = (i+1)+2*d by omega,
      show 3*d+i+1 = (i+1)+3*d by omega, show 4*d+i+1 = (i+1)+4*d by omega]
  tauto

theorem free_iff {s : Finset ℕ} (hs : s ⊆ Finset.Icc 1 117) :
    FreeBits (encode s 117) ↔ NoFive s := by
  constructor
  · intro hf a d hd h₀ h₁ h₂ h₃ h₄
    have lo := (Finset.mem_Icc.mp (hs h₀)).1
    have hi := (Finset.mem_Icc.mp (hs h₄)).2
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have h := (start_bit hs i d).mpr ⟨h₀,h₁,h₂,h₃,h₄⟩
    have he := hf ⟨d-1, by omega⟩
    change lineStarts (encode s 117) ((d-1)+1) = 0 at he
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at he
    simp [he] at h
  · intro hf j
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i _
    rw [show (0 : BitVec 117).getLsbD i = false from BitVec.getLsbD_zero]
    cases h : (lineStarts (encode s 117) (j.val+1)).getLsbD i with
    | false => rfl
    | true =>
      obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := (start_bit hs i (j.val+1)).mp h
      exact (hf (i+1) (j.val+1) (by omega) h₀ h₁ h₂ h₃ h₄).elim

theorem registered_free {s : Finset ℕ} (hf : NoFive s) : (s : Set ℕ).IsAPOfLengthFree 5 := by
  intro t ht
  rintro ⟨a, d, hcard, hset⟩
  have term (j : ℕ) (hj : (j : ℕ∞) < 5) : a+j*d ∈ s := by
    apply ht
    rw [hset]
    exact ⟨j,hj,by simp⟩
  by_cases hd : d = 0
  · subst d
    have ht' : t = {a} := by
      rw [hset]
      ext x
      constructor
      · rintro ⟨j,_,e⟩
        simpa [eq_comm] using e
      · intro hx
        have e : x = a := hx
        exact ⟨0,by decide,by simp [e]⟩
    rw [ht'] at hcard
    simp at hcard
  · exact (hf a d (by omega) (by simpa using term 0 (by decide))
      (by simpa using term 1 (by decide)) (term 2 (by decide)) (term 3 (by decide))
      (term 4 (by decide))).elim

def oldSet : Finset ℕ := {1,2,3,4,6,7,9,11,12,13,14,16,17,18,19,23,26,27,28,31,32,36,37,38,39,41,42,43,44,48,49,51,52,54,57,62,63,64,66,67,68,69,71,73,74,77,78,79,81,82,86,87,92,98,99,100,101,103,104,105,106,108,109,111,113,114,115,116}
def pins : Finset ℕ := {1,2,116,117}
def witness : Finset ℕ := {1,2,3,4,6,7,8,9,11,12,13,14,16,17,18,19,27,28,29,31,32,33,34,36,37,38,39,41,42,43,44,51,52,54,63,64,65,66,68,69,70,71,77,78,79,81,82,83,84,86,92,94,95,97,98,101,103,105,106,107,108,110,111,112,113,115,116,117}
def oldMask : BitVec 117 := 79747743400141440197346969059310959
def pinsMask : BitVec 117 := 124615124604835863084731911901282307
def witnessMask : BitVec 117 := 155430712974063157183565214784142831

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem old_subset : oldSet ⊆ Finset.Icc 1 117 := by decide +kernel
theorem old_card : oldSet.card = 68 := by decide +kernel
theorem encode_old : encode oldSet 117 = oldMask := by decide +kernel
theorem encode_pins : encode pins 117 = pinsMask := by decide +kernel
theorem witness_subset : witness ⊆ Finset.Icc 1 117 := by decide +kernel
theorem witness_card : witness.card = 68 := by decide +kernel
theorem witness_pins : pins ⊆ witness := by decide +kernel
theorem witness_overlap : (witness ∩ oldSet).card = 53 := by decide +kernel
theorem witness_residues : (List.range 5).map (fun r => (witness.filter (fun x => x % 5 = r)).card) =
    [6,16,16,16,14] := by decide +kernel
theorem witness_no_five : NoFive witness := by
  apply (free_iff witness_subset).mp
  have he : encode witness 117 = witnessMask := by decide +kernel
  rw [he]
  unfold FreeBits
  decide +kernel
theorem lower_bound : 68 ≤ Set.IsAPOfLengthFree.maxCard 5 117 := by
  apply le_csSup (a := 68)
  · refine ⟨(Finset.Icc 1 117).card, ?_⟩
    rintro _ ⟨s,hs,_,rfl⟩
    exact Finset.card_le_card hs
  · exact ⟨witness, witness_subset, registered_free witness_no_five, witness_card⟩

end FiveAP117
