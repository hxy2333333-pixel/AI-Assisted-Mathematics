import Lean

/-!
# Fixed short codes for N37
The code arrays are cuts of one circular de Bruijn word of order seven.
No numerical tests are used as a premise of the infinite-word arguments.
-/

namespace N37

def B : Nat := 128

/-- Little-endian encodings, one bit per address in each rotation. -/
def code (e : Bool) (i : Nat) : Bool :=
  (if e then 299424264701940873777405089180414260296 else 338859258606961498706178952326388670592 : Nat).testBit (i % B)

@[simp] theorem code_zero (e : Bool) : code e 0 = false := by cases e <;> decide
@[simp] theorem code_separate (e : Bool) : code e 3 = e := by cases e <;> decide

theorem code_bit_occurs (e bit : Bool) : ∃ s < B, code e s = bit := by
  cases e <;> cases bit
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨7, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩

/-- The first and last three symbols agree for both rotations. -/
theorem code_seam : ∀ i : Fin 3,
    code false i.val = code true i.val ∧
    code false (125 + i.val) = code true (125 + i.val) := by decide

/-- Binary encoding of a cyclic factor with little-endian bit order. -/
def cyclicPattern (e : Bool) (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => cyclicPattern e s k + (if code e (s+k) then 2^k else 0)

def cyclicCount (e : Bool) (k x : Nat) : Nat :=
  (List.range B).countP (fun s => cyclicPattern e s k == x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem code_cyclic_uniform : ∀ (e : Bool) (k : Fin 5) (x : Fin (2 ^ k.val)),
    cyclicCount e k.val x.val = B / (2 ^ k.val) := by decide

end N37

