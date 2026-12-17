import C19.Foundation

/-! Four-letter words. We avoid a quadratic independence computation by
    verifying a congruence on the bulk of each large family. -/
namespace C19
open SimpleGraph ShannonBounds
abbrev X := Fin 19
abbrev W := Fin 4 → X
abbrev G := SimpleGraph.cycleGraph 19
abbrev G4 := SimpleGraph.strongPower G 4

def near (a b : X) : Prop :=
  a = b ∨ (a.val + 1) % 19 = b.val ∨ (b.val + 1) % 19 = a.val

instance (a b : X) : Decidable (near a b) := by unfold near; infer_instance

lemma near_of_conflict (a b : X) (h : a = b ∨ G.Adj a b) : near a b := by
  rcases h with h|h
  · exact .inl h
  rw [SimpleGraph.cycleGraph_adj'] at h
  unfold near
  simp only [Fin.val_sub] at h
  right
  omega

lemma near_of_word {x y : W} (h : conflict G4 x y) (i : Fin 4) : near (x i) (y i) := by
  apply near_of_conflict
  rcases h with h|h
  · exact .inl (congrFun h i)
  · exact h.2 i

/-- Changes of at most one step on C19 are 0 or ±1 modulo 17.
The auxiliary variable t codes these as 1, 0 or 2 respectively. -/
lemma step {a b : X} (h : near a b) :
    ∃ t : ℕ, t ≤ 2 ∧ (a.val + 1) % 17 = (b.val + t) % 17 ∧ (t = 1 → a = b) := by
  rcases h with h|h|h
  · subst b; exact ⟨1, by decide, rfl, fun _ => rfl⟩
  · by_cases ha : a.val = 18
    · exact ⟨2, by decide, by omega, by omega⟩
    · have h1 : a.val + 1 = b.val := by omega
      exact ⟨0, by decide, by rw [h1, Nat.add_zero], by omega⟩
  · by_cases hb : b.val = 18
    · exact ⟨0, by decide, by omega, by omega⟩
    · have h1 : b.val + 1 = a.val := by omega
      exact ⟨2, by decide, by rw [← h1], by omega⟩

def checksum (x : W) : ℕ :=
  ((x 0).val + 2 * (x 1).val + 4 * (x 2).val + 8 * (x 3).val) % 17

lemma regular {x y : W} (hx : checksum x = 0) (hy : checksum y = 0)
    (h : ∀ i, near (x i) (y i)) : x = y := by
  obtain ⟨a, ha, ea, da⟩ := step (h 0)
  obtain ⟨b, hb, eb, db⟩ := step (h 1)
  obtain ⟨c, hc, ec, dc⟩ := step (h 2)
  obtain ⟨d, hd, ed, dd⟩ := step (h 3)
  unfold checksum at hx hy
  have hsum : a + 2*b + 4*c + 8*d = 15 := by omega
  have e0 := da (by omega)
  have e1 := db (by omega)
  have e2 := dc (by omega)
  have e3 := dd (by omega)
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

def digit (k : ℕ) : X := ⟨k % 19, Nat.mod_lt k (by decide)⟩
def unpack (k : ℕ) : W :=
  ![digit (k/6859), digit (k/361), digit (k/19), digit k]
def pack (x : W) : ℕ :=
  6859 * (x 0).val + 361 * (x 1).val + 19 * (x 2).val + (x 3).val

/-- Undo the coordinate permutation, reflections and translations on B. -/
def recover : Bool → W → W
  | false, x => x
  | true, x => ![digit (19-(x 1).val), digit (18-(x 0).val),
                    digit ((x 2).val+14), digit (18-(x 3).val)]

lemma transform (b : Bool) {x y : W} (hc : conflict G4 x y)
    (hx : checksum (recover b x) = 0) (hy : checksum (recover b y) = 0) : x = y := by
  have h := near_of_word hc
  cases b with
  | false => exact regular hx hy h
  | true =>
    have n1 : ∀ a b : X, near a b → near (digit (19-a.val)) (digit (19-b.val)) := by decide +kernel
    have n2 : ∀ a b : X, near a b → near (digit (18-a.val)) (digit (18-b.val)) := by decide +kernel
    have n3 : ∀ a b : X, near a b → near (digit (a.val+14)) (digit (b.val+14)) := by decide +kernel
    have t : recover true x = recover true y := by
      apply regular hx hy
      intro i
      fin_cases i
      · exact n1 _ _ (h 1)
      · exact n2 _ _ (h 0)
      · exact n3 _ _ (h 2)
      · exact n2 _ _ (h 3)
    have r1 : ∀ a b : X, digit (19-a.val) = digit (19-b.val) → a = b := by decide +kernel
    have r2 : ∀ a b : X, digit (18-a.val) = digit (18-b.val) → a = b := by decide +kernel
    have r3 : ∀ a b : X, digit (a.val+14) = digit (b.val+14) → a = b := by decide +kernel
    funext i
    fin_cases i
    · exact r2 _ _ (congrFun t 1)
    · exact r1 _ _ (congrFun t 0)
    · exact r3 _ _ (congrFun t 2)
    · exact r2 _ _ (congrFun t 3)

def shift (x : X) (i : Fin 3) : X := digit (x.val + 18 + i.val)
def around (x : W) (i j k l : Fin 3) : W :=
  ![shift (x 0) i,shift (x 1) j,shift (x 2) k,shift (x 3) l]

lemma neighbor {x y : W} (h : conflict G4 x y) :
    ∃ i j k l, around x i j k l = y := by
  have n : ∀ a b : X, near a b → ∃ i, shift a i = b := by decide +kernel
  obtain ⟨i, hi⟩ := n _ _ (near_of_word h 0)
  obtain ⟨j, hj⟩ := n _ _ (near_of_word h 1)
  obtain ⟨k, hk⟩ := n _ _ (near_of_word h 2)
  obtain ⟨l, hl⟩ := n _ _ (near_of_word h 3)
  refine ⟨i,j,k,l,?_⟩
  funext a
  fin_cases a
  · exact hi
  · exact hj
  · exact hk
  · exact hl

end C19
