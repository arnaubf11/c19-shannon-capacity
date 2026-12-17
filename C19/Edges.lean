import C19.Small

/-! For each exception, test all 81 possibilities for an equal or adjacent
word in a relevant bulk family. We evaluate using natural numbers, then
identify the test definitionally with the check on words in the graph. -/
namespace C19
open SimpleGraph ShannonBounds Letter
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def shifted (b : Bool) (k i j s t : ℕ) : Bool :=
  let a := (k/6859%19 + 18 + i)%19
  let u := (k/361%19 + 18 + j)%19
  let v := (k/19%19 + 18 + s)%19
  let z := (k%19 + 18 + t)%19
  let sum := if b then
    (19-u)%19 + 2*((18-a)%19) + 4*((v+14)%19) + 8*((18-z)%19)
    else a + 2*u + 4*v + 8*z
  sum%17 == 0 && keepIndex b (6859*a + 361*u + 19*v + z)

theorem shifted_eq (b : Bool) (k : ℕ) (i j s t : Fin 3) :
    shifted b k i.val j.val s.val t.val = allowed b (around (unpack k) i j s t) := by
  cases b <;> rfl

def each (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2
lemma each_true {f : ℕ → Bool} (h : each f = true) (i : Fin 3) : f i.val = true := by
  simp only [each, Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2

def safe (b : Bool) (k : ℕ) : Bool :=
  each fun i => each fun j => each fun s => each fun t => !shifted b k i j s t

lemma safe_spec {b : Bool} {k : ℕ} (h : safe b k = true) (i j s t : Fin 3) :
    allowed b (around (unpack k) i j s t) = false := by
  have ht := each_true (each_true (each_true (each_true h i) j) s) t
  rw [← shifted_eq]
  simpa using ht

theorem safe_ids (t : Bool) (a : Letter)
    (h : (if t then B else N) = a ∨ (if t then B else N).sep a = true) :
    (ids a).all (safe t) = true := by
  cases t <;> cases a <;> simp [Letter.sep] at h <;> decide +kernel

theorem small_around (t : Bool) (a : Letter)
    (h : (if t then B else N) = a ∨ (if t then B else N).sep a = true)
    (x : W) (hx : x ∈ small a) (i j s l : Fin 3) :
    allowed t (around x i j s l) = false := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (mem_tiny hx)
  exact safe_spec (List.all_eq_true.mp (safe_ids t a h) k hk) i j s l

end C19
