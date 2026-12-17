import C19.Geometry

/-! The four-letter upper bound from the note. Each word is counted twice
by the two edges of the cycle incident to its first coordinate. Within
each edge, deleting this coordinate preserves distinguishability. -/
namespace C19
open SimpleGraph ShannonBounds
set_option maxHeartbeats 1200000

noncomputable def M (d : ℕ) : ℕ := (strongPower G d).indepNum

def slice {d : ℕ} (S : Finset (Fin (d+1) → X)) (a : X) :=
  S.filter fun x => a ∈ ({x 0, x 0 + 1} : Finset X)

lemma head_conflict {u v a : X} (hu : a ∈ ({u,u+1} : Finset X))
    (hv : a ∈ ({v,v+1} : Finset X)) : u = v ∨ G.Adj u v := by
  have e : ∀ b : X, G.Adj b (b+1) := by decide +kernel
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with h|h <;> rcases hv with k|k
  · exact .inl (h.symm.trans k)
  · rw [h.symm, k]; exact .inr (e v).symm
  · rw [k.symm, h]; exact .inr (e u)
  · exact .inl (add_right_cancel (h.symm.trans k))

lemma slice_le {d : ℕ} (S : Finset (Fin (d+1) → X)) (hi : (strongPower G (d+1)).IsIndepSet ↑S)
    (a : X) : (slice S a).card ≤ M d := by
  let f : (Fin (d+1) → X) → Fin d → X := fun x i => x i.succ
  have no : ∀ x ∈ slice S a, ∀ y ∈ slice S a, x ≠ y →
      ¬ (∀ i, f x i = f y i ∨ G.Adj (f x i) (f y i)) := by
    intro x hx y hy hne h
    obtain ⟨hx', hu⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy', hv⟩ := Finset.mem_filter.mp hy
    apply hi hx' hy' hne
    refine ⟨hne, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact head_conflict hu hv
    | succ j => exact h j
  have inj : Set.InjOn f ↑(slice S a) := by
    intro x hx y hy h
    by_contra hne
    exact no x hx y hy hne fun i => .inl (congrFun h i)
  have hi' : (strongPower G d).IsIndepSet ↑((slice S a).image f) := by
    intro u hu v hv hne hadj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    exact no x hx y hy (fun e => hne (congrArg f e)) hadj.2
  rw [← Finset.card_image_of_injOn inj]
  exact hi'.card_le_indepNum

lemma sum_slices {d : ℕ} (S : Finset (Fin (d+1) → X)) :
    ∑ a : X, (slice S a).card = 2*S.card := by
  have hne : ∀ b : X, b ≠ b+1 := by decide +kernel
  simp only [slice, Finset.card_filter]
  rw [Finset.sum_comm]
  have h (x : Fin (d+1) → X) :
      ∑ a : X, (if a ∈ ({x 0, x 0 + 1} : Finset X) then 1 else 0 : ℕ) = 2 := by
    rw [← Finset.card_filter]
    have e : (Finset.univ.filter fun a : X => a ∈ ({x 0, x 0 + 1} : Finset X)) =
        ({x 0, x 0 + 1} : Finset X) := by
      ext a
      simp
    rw [e, Finset.card_pair (hne (x 0))]
  simp_rw [h]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem length_step (d : ℕ) : 2 * M (d+1) ≤ 19 * M d := by
  obtain ⟨S, hs⟩ := SimpleGraph.maximumIndepSet_exists (G := strongPower G (d+1))
  have hc : S.card = M (d+1) := SimpleGraph.maximumIndepSet_card_eq_indepNum S hs
  rw [← hc, ← sum_slices]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => slice_le S hs.isIndepSet a)
  simpa [X] using h

theorem four_upper : (strongPower G 4).indepNum ≤ 7666 := by
  have h0 : M 0 ≤ 1 := by
    obtain ⟨S, hs⟩ := SimpleGraph.maximumIndepSet_exists (G := strongPower G 0)
    have hc : S.card = M 0 := SimpleGraph.maximumIndepSet_card_eq_indepNum S hs
    rw [← hc]
    simpa [X] using Finset.card_le_univ S
  have h1 : 2*M 1 ≤ 19*M 0 := length_step 0
  have h2 : 2*M 2 ≤ 19*M 1 := length_step 1
  have h3 : 2*M 3 ≤ 19*M 2 := length_step 2
  have h4 : 2*M 4 ≤ 19*M 3 := length_step 3
  change M 4 ≤ 7666
  omega

end C19
