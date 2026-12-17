import C19.Rules
import C19.Geometry

/-! Separate the formal existence of a family of codes from evaluation
of its length and cardinalities. The same operations carry both proofs. -/
namespace C19
open SimpleGraph ShannonBounds Letter
set_option maxHeartbeats 2000000

structure Profile where
  len : ℕ
  w : Letter → ℕ

def start : Profile :=
  ⟨4, fun
  | B => 7663
  | N => 7660
  | O => 0
  | _ => 3⟩

def Valid (p : Profile) : Prop :=
  ∃ R : Realisation Letter Letter.sep (strongPower G p.len), ∀ a, R.w a = p.w a

def combine {q : ℕ} (S : Subst Letter Letter.sep q) (p : Fin q → Profile) : Profile :=
  ⟨∑ i, (p i).len, fun a => ∑ x ∈ S.T a, ∏ i, (p i).w (x i)⟩

lemma valid_combine {q : ℕ} (S : Subst Letter Letter.sep q) (p : Fin q → Profile)
    (h : ∀ i, Valid (p i)) : Valid (combine S p) := by
  unfold Valid at h
  choose R hR using h
  refine ⟨Realisation.multiSubst (fun i => (p i).len) R S, ?_⟩
  intro a
  rw [w_multiSubst]
  simp only [hR, combine]

def pair (p q : Profile) := combine S2b ![p, q]
def triple (p q r : Profile) := combine S3c ![p, q, r]

lemma valid_pair {p q : Profile} (hp : Valid p) (hq : Valid q) : Valid (pair p q) := by
  apply valid_combine
  intro i
  fin_cases i
  · exact hp
  · exact hq

lemma valid_triple {p q r : Profile} (hp : Valid p) (hq : Valid q) (hr : Valid r) :
    Valid (triple p q r) := by
  apply valid_combine
  intro i
  fin_cases i
  · exact hp
  · exact hq
  · exact hr

def total (t : Fin 3 → Profile) : ℕ × ℕ :=
  (∑ i, (t i).len, ∑ x ∈ K3a.C, ∏ i, (t i).w (x i))

def finish (p q r : Profile) := total ![p, q, r]

def Achieved (v : ℕ × ℕ) : Prop := v.2 ≤ (strongPower G v.1).indepNum

lemma achieved_total (t : Fin 3 → Profile) (h : ∀ i, Valid (t i)) :
    Achieved (total t) := by
  unfold Valid at h
  choose R hR using h
  have ht := le_indepNum_multiCode (fun i => (t i).len) R K3a
  simp only [hR] at ht
  exact ht

lemma achieved_finish {p q r : Profile} (hp : Valid p) (hq : Valid q) (hr : Valid r) :
    Achieved (finish p q r) := by
  apply achieved_total
  intro i
  fin_cases i
  · exact hp
  · exact hq
  · exact hr

lemma strict_root {a b m d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a^d < m*b^d) :
    (a : ℝ) / (b : ℝ) < (m : ℝ) ^ (1/(d : ℝ)) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast hd),
    Real.rpow_natCast, div_pow, div_lt_iff₀ (by positivity)]
  exact_mod_cast h

lemma strict_lower {a b m d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a^d < m*b^d)
    (hα : m ≤ (strongPower G d).indepNum) :
    (a : ℝ) / (b : ℝ) < shannonCapacity G := by
  apply lt_of_lt_of_le _ (shannonCapacity_ge_root G d hd)
  exact strict_root hb hd (lt_of_lt_of_le h (Nat.mul_le_mul_right _ hα))

end C19
