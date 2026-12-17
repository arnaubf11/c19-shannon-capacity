import C19.Data

/-! Every exception is checked against the other exceptions, as well as
the 3^4 possible neighbors in the relevant large families. The list
representation keeps these checks independent of Finset normalization. -/
namespace C19
open SimpleGraph ShannonBounds Letter
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 5000

def countSmall : Letter → ℕ
  | B => 30 | N => 10 | O => 0 | _ => 3

def ids : Letter → List ℕ
  | B => [13737, 27474, 41211, 54948, 123479, 123490, 123501, 123518, 123529, 123540, 123567, 123578, 123606, 123617, 123645, 123656, 123684, 123695, 123723, 123734, 123762, 123773, 123801, 123812, 130074, 130113, 130152, 130191, 130230, 130269]
  | N => [124602, 125305, 126008, 126711, 130022, 130059, 130096, 130133, 130170, 130207]
  | A => [6859, 123899, 129985]
  | D => [116603, 129675, 130289]
  | O => []
  | H => [123462, 130036, 130308]
  | V => [0, 123538, 129966]


def tiny (a : Letter) := (ids a).map unpack
theorem small_eq (a : Letter) : small a = (tiny a).toFinset := by cases a <;> rfl

theorem mem_tiny {x : W} {a : Letter} (h : x ∈ small a) : x ∈ tiny a := by
  rw [small_eq] at h
  exact List.mem_toFinset.mp h

theorem small_card (a : Letter) : (small a).card = countSmall a := by
  have ht : ((tiny a).map pack).Nodup := by cases a <;> decide +kernel
  rw [small_eq, List.toFinset_card_of_nodup (List.Nodup.of_map pack ht)]
  cases a <;> decide +kernel

def touches (x y : ℕ) : Bool :=
  x == y || (x+1)%19 == y || (y+1)%19 == x

def close (k l : ℕ) : Bool :=
  touches (k/6859%19) (l/6859%19) && touches (k/361%19) (l/361%19) &&
  touches (k/19%19) (l/19%19) && touches (k%19) (l%19)

lemma touch_near {a b : X} (h : near a b) : touches a.val b.val = true := by
  simp only [touches, Bool.or_eq_true, beq_iff_eq]
  rcases h with h|h|h
  · exact .inl (.inl (congrArg Fin.val h))
  · exact .inl (.inr h)
  · exact .inr h

lemma close_of_conflict {k l : ℕ} (h : conflict G4 (unpack k) (unpack l)) :
    close k l = true := by
  simp only [close, Bool.and_eq_true]
  exact ⟨⟨⟨touch_near (near_of_word h 0), touch_near (near_of_word h 1)⟩,
    touch_near (near_of_word h 2)⟩, touch_near (near_of_word h 3)⟩

theorem tiny_ok (a : Letter) :
    ((ids a).all fun k => (ids a).all fun l => !close k l || k == l) = true := by
  cases a <;> decide +kernel

theorem small_ok (a : Letter) (x : W) (hx : x ∈ small a) (y : W) (hy : y ∈ small a)
    (hne : x ≠ y) (hadj : G4.Adj x y) : False := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (mem_tiny hx)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (mem_tiny hy)
  have e := List.all_eq_true.mp (List.all_eq_true.mp (tiny_ok a) k hk) l hl
  have hc := close_of_conflict (k := k) (l := l) (.inr hadj)
  simp [hc] at e
  exact hne (congrArg unpack e)

theorem tiny_sep : ∀ a b : Letter, a.sep b = true →
    ((ids a).all fun k => (ids b).all fun l => !close k l) = true := by decide +kernel

theorem small_sep (a b : Letter) (h : a.sep b = true) (x : W) (hx : x ∈ small a)
    (y : W) (hy : y ∈ small b) (hc : conflict G4 x y) : False := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (mem_tiny hx)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (mem_tiny hy)
  have e := List.all_eq_true.mp (List.all_eq_true.mp (tiny_sep a b h) k hk) l hl
  simp [close_of_conflict hc] at e

end C19
