import C19.Compact
import C19.Refined

/-! Exact power comparisons give strict decimal bounds in the reals.
The only remaining input here is the four-letter realisation. -/
namespace C19
open SimpleGraph ShannonBounds Letter
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

lemma upper_root {a b m d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : m*b^d < a^d) :
    (m : ℝ) ^ (1/(d : ℝ)) < (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [one_div, Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast hd),
    Real.rpow_natCast, div_pow, lt_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem refined_root :
    9.357270996126314 < (refinedSize : ℝ) ^ (1 / (14372 : ℝ)) ∧
    (refinedSize : ℝ) ^ (1 / (14372 : ℝ)) < 9.357270996126315 := by
  constructor
  · have h := strict_root (by decide) (by decide) refined_powers.1
    norm_num only [Nat.cast_ofNat] at h
    convert h using 1
    norm_num
  · have h := upper_root (by decide) (by decide) refined_powers.2
    norm_num only [Nat.cast_ofNat] at h
    convert h using 1
    norm_num

theorem compact_root :
    9.357270873379093 < (compactSize : ℝ) ^ (1 / (14580 : ℝ)) ∧
    (compactSize : ℝ) ^ (1 / (14580 : ℝ)) < 9.357270873379094 := by
  constructor
  · have h := strict_root (by decide) (by decide) compact_powers.1
    norm_num only [Nat.cast_ofNat] at h
    convert h using 1
    norm_num
  · have h := upper_root (by decide) (by decide) compact_powers.2
    norm_num only [Nat.cast_ofNat] at h
    convert h using 1
    norm_num

theorem from_indep {m d : ℕ} (hd : 0 < d) (h : m ≤ (strongPower G d).indepNum) :
    (m : ℝ) ^ (1 / (d : ℝ)) ≤ shannonCapacity G := by
  apply le_trans _ (shannonCapacity_ge_root G d hd)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)

/-- Two separated outputs may be combined to give an independent set. -/
lemma union_le {p : Profile} (h : Valid p) :
    p.w B + p.w V ≤ (strongPower G p.len).indepNum := by
  obtain ⟨R, hw⟩ := h
  have hs := R.hsep B V rfl
  have hd : Disjoint (R.P B) (R.P V) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hs x hx x hy (.inl rfl)
  have hi : (strongPower G p.len).IsIndepSet ↑(R.P B ∪ R.P V) := by
    intro x hx y hy hne hadj
    rcases Finset.mem_union.mp hx with h1|h1 <;> rcases Finset.mem_union.mp hy with h2|h2
    · exact R.hindep B h1 h2 hne hadj
    · exact hs x h1 y h2 (.inr hadj)
    · exact hs y h2 x h1 (.inr hadj.symm)
    · exact R.hindep V h1 h2 hne hadj
  have hc := SimpleGraph.IsIndepSet.card_le_indepNum hi
  rw [Finset.card_union_of_disjoint hd] at hc
  rw [← hw, ← hw]
  exact hc

end C19
