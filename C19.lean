import C19.Upper
import C19.Base
import C19.Bounds

/-! # A lower bound on the Shannon capacity of C₁₉

The final statements use Mathlib's cycleGraph and independence number.
The capacity and strong power are defined in C19.Foundation.
The two root enclosures in C19.Bounds refer to the sizes of the
constructed codes, not to the capacity itself. -/

namespace C19
open SimpleGraph ShannonBounds Letter
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000

theorem four_letter : 7666 ≤ (strongPower (cycleGraph 19) 4).indepNum := by
  exact union_le start_valid

theorem four_optimal : (strongPower (cycleGraph 19) 4).indepNum = 7666 :=
  le_antisymm four_upper four_letter

theorem eight_letter : 58767565 ≤ (strongPower (cycleGraph 19) 8).indepNum := by
  have h := union_le (vp2 start_valid)
  have hl : p2.len = 8 := by decide +kernel
  have hw : p2.w B + p2.w V = 58767565 := by decide +kernel
  rw [hl, hw] at h
  exact h

theorem compact_independence :
    compactSize ≤ (strongPower (cycleGraph 19) 14580).indepNum := by
  have h := compact_ok start_valid
  rw [compact_count] at h
  exact h

theorem refined_independence :
    refinedSize ≤ (strongPower (cycleGraph 19) 14372).indepNum := by
  have h := refined_ok start_valid
  rw [refined_count] at h
  exact h

theorem compact_lower_bound : (9.357270873379093 : ℝ) < shannonCapacity (cycleGraph 19) := by
  have h := from_indep (by decide) compact_independence
  norm_num only [Nat.cast_ofNat] at h
  exact lt_of_lt_of_le compact_root.1 h

/-- The strict lower bound. No assumptions on the starting profile or
numerical values are left as hypotheses. -/
theorem lower_bound : (9.357270996126314 : ℝ) < shannonCapacity (cycleGraph 19) := by
  have h := from_indep (by decide) refined_independence
  norm_num only [Nat.cast_ofNat] at h
  exact lt_of_lt_of_le refined_root.1 h

/- The sharper bound and its full arithmetic certificate are part of the
   main build. They require no comparison data. -/
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

theorem refined_residue : refinedSize % 1000000007 = 847568781 := by decide +kernel
theorem compact_residue : compactSize % 1000000007 = 441524460 := by decide +kernel

noncomputable def refinedRate : ℝ := (refinedSize : ℝ) ^ (1 / (14372 : ℝ))

theorem refined_interval30 :
    9.357270996126314544430392848185 < refinedRate ∧ refinedRate < 9.357270996126314544430392848186 := by
  have hp : (9357270996126314544430392848185 : ℕ) ^ 14372 < refinedSize * (1000000000000000000000000000000 : ℕ) ^ 14372 ∧
      refinedSize * (1000000000000000000000000000000 : ℕ) ^ 14372 < (9357270996126314544430392848186 : ℕ) ^ 14372 := by
    constructor <;> decide +kernel
  unfold refinedRate
  constructor
  · have h := strict_root (by decide) (by decide) hp.1
    norm_num only [Nat.cast_ofNat] at h
    convert h using 1
    norm_num
  · have h := upper_root (by decide) (by decide) hp.2
    norm_num only [Nat.cast_ofNat] at h
    convert h using 1
    norm_num

theorem rate_le_capacity : refinedRate ≤ shannonCapacity (cycleGraph 19) := by
  have h := from_indep (by decide) refined_independence
  norm_num only [Nat.cast_ofNat] at h
  exact h

theorem stronger_decimal_bound :
    (9.357270996126314544430392848185 : ℝ) < shannonCapacity (cycleGraph 19) :=
  lt_of_lt_of_le refined_interval30.1 rate_le_capacity

end C19

#check C19.lower_bound
#print axioms C19.start_valid
#print axioms C19.four_letter
#print axioms C19.four_optimal
#print axioms C19.eight_letter
#print axioms C19.compact_independence
#print axioms C19.refined_independence
#print axioms C19.compact_root
#print axioms C19.refined_root
#print axioms C19.compact_lower_bound
#print axioms C19.lower_bound

#check C19.stronger_decimal_bound
#print axioms C19.base_weights
#print axioms C19.refined_residue
#print axioms C19.compact_residue
#print axioms C19.refined_interval30
#print axioms C19.stronger_decimal_bound
