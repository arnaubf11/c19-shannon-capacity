import C19.Check
import C19.Edges
import C19.Profiles

/-! Combine the two large independent sets with the exceptional words.
This discharges the sole premise of the two construction plans. -/
namespace C19
open SimpleGraph ShannonBounds Letter
set_option maxHeartbeats 1000000
attribute [local irreducible] bulk small

lemma flip {x y : W} (h : conflict G4 x y) : conflict G4 y x :=
  h.elim (fun e => .inl e.symm) (fun a => .inr a.symm)

lemma small_bulk (t : Bool) (a : Letter)
    (h : (if t then B else N) = a ∨ (if t then B else N).sep a = true) :
    ShannonBounds.Sep G4 (small a) (bulk t) := by
  intro x hx y hy hc
  obtain ⟨i,j,k,l,rfl⟩ := neighbor hc
  have ha := small_around t a h x hx i j k l
  rw [bulk_ok t hy] at ha
  contradiction

lemma small_core (a b : Letter) (h : a = b ∨ a.sep b = true) :
    ShannonBounds.Sep G4 (small b) (core a) := by
  cases a with
  | B => exact small_bulk true b h
  | N => exact small_bulk false b h
  | _ => simp [ShannonBounds.Sep, core]

lemma core_indep (a : Letter) : G4.IsIndepSet ↑(core a) := by
  cases a with
  | B => exact bulk_indep true
  | N => exact bulk_indep false
  | _ => intro x hx; simp [core] at hx

lemma core_source (a : Letter) (x : W) (hx : x ∈ core a) : a = B ∨ a = N := by
  cases a with
  | B => exact .inl rfl
  | N => exact .inr rfl
  | _ => exact False.elim ((Finset.notMem_empty x) hx)

lemma core_sep (a b : Letter) (h : a.sep b = true) : ShannonBounds.Sep G4 (core a) (core b) := by
  intro x hx y hy
  rcases core_source a x hx with rfl|rfl <;>
    rcases core_source b y hy with rfl|rfl <;> contradiction

def base : Realisation Letter Letter.sep G4 where
  P := family
  hindep := by
    intro a x hx y hy hne hadj
    rcases Finset.mem_union.mp hx with h1|h1 <;> rcases Finset.mem_union.mp hy with h2|h2
    · exact core_indep a h1 h2 hne hadj
    · exact small_core a a (.inl rfl) y h2 x h1 (.inr hadj.symm)
    · exact small_core a a (.inl rfl) x h1 y h2 (.inr hadj)
    · exact small_ok a x h1 y h2 hne hadj
  hsep := by
    intro a b hab x hx y hy hc
    have hba : b.sep a = true := (sep_symm b a).trans hab
    rcases Finset.mem_union.mp hx with h1|h1 <;> rcases Finset.mem_union.mp hy with h2|h2
    · exact core_sep a b hab x h1 y h2 hc
    · exact small_core a b (.inr hab) y h2 x h1 (flip hc)
    · exact small_core b a (.inr hba) x h1 y h2 hc
    · exact small_sep a b hab x h1 y h2 hc

/-- Weights of the explicit realisation, before existential abstraction. -/
theorem base_weights (a : Letter) : base.w a = start.w a := by
  change (core a ∪ small a).card = start.w a
  have h : Disjoint (core a) (small a) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact small_core a a (.inl rfl) x hy x hx (.inl rfl)
  rw [Finset.card_union_of_disjoint h, small_card]
  cases a with
  | B => rw [show core B = bulk true from rfl, bulk_card]; rfl
  | N => rw [show core N = bulk false from rfl, bulk_card]; rfl
  | _ => rfl

theorem start_valid : Valid start := ⟨base, base_weights⟩

end C19
