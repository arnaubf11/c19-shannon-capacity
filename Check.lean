import C19.Data

/-! Each bulk list is strictly increasing, and each decoded member passes
the congruence and exclusion checks. No external checker is required. -/
namespace C19
open SimpleGraph ShannonBounds Letter
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Evaluate the congruence directly on the four base-19 digits. -/
def onDigits (b : Bool) (k : ℕ) : Bool :=
  let a := k/6859%19
  let u := k/361%19
  let v := k/19%19
  let z := k%19
  let s := if b then
    (19-u)%19 + 2*((18-a)%19) + 4*((v+14)%19) + 8*((18-z)%19)
    else a + 2*u + 4*v + 8*z
  s%17 == 0 && keepIndex b k

lemma encode_decode {k : ℕ} (h : k < 130321) : pack (unpack k) = k := by
  change 6859 * (k/6859%19) + 361 * (k/361%19) + 19 * (k/19%19) + k%19 = k
  omega

lemma onDigits_spec {k : ℕ} (h : k < 130321) (b : Bool) :
    onDigits b k = allowed b (unpack k) := by
  unfold allowed
  rw [encode_decode h]
  cases b <;> rfl

def scan (b : Bool) : List ℕ → ℕ → ℕ → Bool
  | [], lo, hi => decide (lo ≤ hi)
  | k :: ks, lo, hi =>
    decide (lo ≤ k) && decide (k < 130321) && onDigits b k && scan b ks (k+1) hi

lemma scan_weaken {b : Bool} {l : List ℕ} {lo m hi : ℕ} (h : lo ≤ m)
    (v : scan b l m hi = true) : scan b l lo hi = true := by
  cases l with
  | nil => simpa [scan] using le_trans h (of_decide_eq_true v : m ≤ hi)
  | cons k ks =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at v ⊢
    exact ⟨⟨⟨le_trans h v.1.1.1, v.1.1.2⟩, v.1.2⟩, v.2⟩

lemma scan_append {b : Bool} {l r : List ℕ} {lo m hi : ℕ}
    (v : scan b l lo m = true) (w : scan b r m hi = true) :
    scan b (l ++ r) lo hi = true := by
  induction l generalizing lo with
  | nil => exact scan_weaken (of_decide_eq_true v : lo ≤ m) w
  | cons k ks ih =>
    simp only [List.cons_append, scan, Bool.and_eq_true] at v ⊢
    exact ⟨v.1, ih v.2⟩

theorem scan_sound {b : Bool} {l : List ℕ} {lo hi : ℕ} (h : scan b l lo hi = true) :
    (l.map unpack).Nodup ∧ ∀ x ∈ l.map unpack, lo ≤ pack x ∧ allowed b x = true := by
  induction l generalizing lo with
  | nil => simp
  | cons k ks ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, hlt⟩, ha⟩, hs⟩ := h
    have hk := encode_decode hlt
    rw [onDigits_spec hlt] at ha
    obtain ⟨hn, ht⟩ := ih hs
    rw [List.map_cons, List.nodup_cons]
    refine ⟨⟨?_, hn⟩, ?_⟩
    · intro hm
      have := (ht _ hm).1
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨hk.symm ▸ hl, ha⟩
      · exact ⟨le_trans (by omega : lo ≤ k+1) (ht x hx).1, (ht x hx).2⟩

theorem sizes (b : Bool) : (raw b).length = if b then 7633 else 7650 := by
  cases b <;> decide +kernel

private theorem okbatchB0 : scan true batchB0 0 13116 = true := by decide +kernel
private theorem okbatchB1 : scan true batchB1 13116 26194 = true := by decide +kernel
private theorem okbatchB2 : scan true batchB2 26194 39322 = true := by decide +kernel
private theorem okbatchB3 : scan true batchB3 39322 52413 = true := by decide +kernel
private theorem okbatchB4 : scan true batchB4 52413 65540 = true := by decide +kernel
private theorem okbatchB5 : scan true batchB5 65540 78629 = true := by decide +kernel
private theorem okbatchB6 : scan true batchB6 78629 91720 = true := by decide +kernel
private theorem okbatchB7 : scan true batchB7 91720 104808 = true := by decide +kernel
private theorem okbatchB8 : scan true batchB8 104808 117886 = true := by decide +kernel
private theorem okbatchB9 : scan true batchB9 117886 130321 = true := by decide +kernel

theorem okB : scan true rawB 0 130321 = true :=
  scan_append (scan_append (scan_append (scan_append (scan_append (scan_append (scan_append (scan_append (scan_append okbatchB0 okbatchB1) okbatchB2) okbatchB3) okbatchB4) okbatchB5) okbatchB6) okbatchB7) okbatchB8) okbatchB9

private theorem okbatchN0 : scan false batchN0 0 13089 = true := by decide +kernel
private theorem okbatchN1 : scan false batchN1 13089 26219 = true := by decide +kernel
private theorem okbatchN2 : scan false batchN2 26219 39285 = true := by decide +kernel
private theorem okbatchN3 : scan false batchN3 39285 52393 = true := by decide +kernel
private theorem okbatchN4 : scan false batchN4 52393 65486 = true := by decide +kernel
private theorem okbatchN5 : scan false batchN5 65486 78552 = true := by decide +kernel
private theorem okbatchN6 : scan false batchN6 78552 91645 = true := by decide +kernel
private theorem okbatchN7 : scan false batchN7 91645 104753 = true := by decide +kernel
private theorem okbatchN8 : scan false batchN8 104753 117836 = true := by decide +kernel
private theorem okbatchN9 : scan false batchN9 117836 130321 = true := by decide +kernel

theorem okN : scan false rawN 0 130321 = true :=
  scan_append (scan_append (scan_append (scan_append (scan_append (scan_append (scan_append (scan_append (scan_append okbatchN0 okbatchN1) okbatchN2) okbatchN3) okbatchN4) okbatchN5) okbatchN6) okbatchN7) okbatchN8) okbatchN9

theorem scan_ok (b : Bool) : scan b (raw b) 0 130321 = true := by
  cases b
  · exact okN
  · exact okB

theorem bulk_card (b : Bool) : (bulk b).card = if b then 7633 else 7650 := by
  rw [bulk, List.toFinset_card_of_nodup (scan_sound (scan_ok b)).1, List.length_map, sizes]

theorem bulk_ok (b : Bool) {x : W} (hx : x ∈ bulk b) : allowed b x = true :=
  ((scan_sound (scan_ok b)).2 x (List.mem_toFinset.mp hx)).2

lemma bulk_checksum (b : Bool) {x : W} (hx : x ∈ bulk b) : checksum (recover b x) = 0 := by
  have hh := bulk_ok b hx
  simp only [allowed, Bool.and_eq_true, beq_iff_eq] at hh
  exact hh.1

theorem bulk_indep (b : Bool) : G4.IsIndepSet ↑(bulk b) := by
  intro x hx y hy hne hadj
  exact hne (transform b (.inr hadj) (bulk_checksum b hx) (bulk_checksum b hy))

end C19
