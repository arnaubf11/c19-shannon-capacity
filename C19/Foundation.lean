/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
set_option linter.unusedSectionVars false
/- Modified for C19Capacity. This module combines selected lemmas from
   Defs, Lift, Layered and PortRealisation of the BPZ repository.
   Only the heterogeneous product and the required separation system are kept. -/

/-!
# The strong product, the strong power, and the Shannon capacity

These are the definitions the capacity bounds use.

`shannonCapacity G` is `⨆ n, α(G^⊠(n+1))^(1/(n+1))`, the usual supremum, and
`shannonCapacity_ge_root` is the bound that turns one independent set in one
strong power into a lower bound on the capacity.  `indepNum` is Mathlib's.
-/

namespace ShannonBounds

variable {U V W : Type*}

/-- The strong product of two simple graphs.
    Vertices (a,x) and (b,y) are adjacent iff
    (a = b ∨ a ~ b) ∧ (x = y ∨ x ~ y) and (a,x) ≠ (b,y). -/
def strongProduct (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ G.Adj p.1 q.1) ∧ (p.2 = q.2 ∨ H.Adj p.2 q.2)
  symm := by
    intro p q ⟨hne, h1, h2⟩
    refine ⟨hne.symm, ?_, ?_⟩
    · cases h1 with
      | inl h => left; exact h.symm
      | inr h => right; exact h.symm
    · cases h2 with
      | inl h => left; exact h.symm
      | inr h => right; exact h.symm
  loopless := ⟨fun _ ⟨hne, _, _⟩ => (hne rfl).elim⟩

@[inherit_doc] infixl:70 " ⊠ " => strongProduct

end ShannonBounds

namespace SimpleGraph

variable {V W : Type*}

/-- The n-th strong power of a graph G^⊠n.
    Vertices are functions `Fin n → V`, and two vertices f, g are adjacent iff
    f ≠ g and for all i, either f(i) = g(i) or f(i) ~ g(i) in G. -/
def strongPower (G : SimpleGraph V) (n : ℕ) : SimpleGraph (Fin n → V) where
  Adj f g := f ≠ g ∧ ∀ i, f i = g i ∨ G.Adj (f i) (g i)
  symm := by
    intro f g ⟨hne, h⟩
    refine ⟨hne.symm, fun i => ?_⟩
    cases h i with
    | inl heq => left; exact heq.symm
    | inr hadj => right; exact hadj.symm
  loopless := ⟨fun _ ⟨hne, _⟩ => (hne rfl).elim⟩

/-- A cohomomorphism from G to H implies α(G) ≤ α(H).
    A cohomomorphism maps distinct non-adjacent pairs to distinct non-adjacent pairs,
    so it maps independent sets injectively to independent sets. -/
theorem independenceNumber_le_of_cohomomorphism [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : ∀ u v, u ≠ v → ¬G.Adj u v → f u ≠ f v ∧ ¬H.Adj (f u) (f v)) :
    G.indepNum ≤ H.indepNum := by
  classical
  obtain ⟨S, hSmax⟩ := SimpleGraph.maximumIndepSet_exists (G := G)
  have hS_indep : G.IsIndepSet (S : Set V) :=
    (SimpleGraph.isMaximumIndepSet_iff G S).1 hSmax |>.1
  let fS := S.image f
  have hfS_indep : H.IsIndepSet (fS : Set W) := by
    apply (SimpleGraph.isIndepSet_iff H).2
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    have hxy : x ≠ y := fun h => huv (by simp [h])
    have hpair := (SimpleGraph.isIndepSet_iff G).1 hS_indep
    have hnadj : ¬ G.Adj x y := hpair (by simpa using hx) (by simpa using hy) hxy
    exact fun hadj => (hf x y hxy hnadj).2 hadj
  have hf_inj : Set.InjOn f ↑S := by
    intro x hx y hy hxy
    by_contra hne
    have hpair := (SimpleGraph.isIndepSet_iff G).1 hS_indep
    have hnadj : ¬ G.Adj x y := hpair (by simpa using hx) (by simpa using hy) hne
    exact (hf x y hne hnadj).1 hxy
  have hcard : fS.card = S.card := Finset.card_image_of_injOn hf_inj
  have hle : S.card ≤ H.indepNum := by
    simpa [hcard] using SimpleGraph.IsIndepSet.card_le_indepNum (G := H) (t := fS) hfS_indep
  have hS_card : S.card = G.indepNum := by
    simpa using SimpleGraph.maximumIndepSet_card_eq_indepNum (G := G) S hSmax
  calc G.indepNum = S.card := hS_card.symm
    _ ≤ H.indepNum := hle

/-- A graph isomorphism is a cohomomorphism. -/
private lemma iso_is_cohomomorphism' {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    ∀ u v, u ≠ v → ¬G.Adj u v → f u ≠ f v ∧ ¬H.Adj (f u) (f v) := by
  intro u v huv hnadj
  exact ⟨fun h => huv (f.injective h), fun hadj => hnadj (f.map_rel_iff'.mp hadj)⟩

set_option linter.unusedFintypeInType false in

/-- Independence number is monotone under graph isomorphisms. -/
private lemma indepNum_le_of_iso' [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.indepNum ≤ H.indepNum :=
  independenceNumber_le_of_cohomomorphism G H f (iso_is_cohomomorphism' f)

set_option linter.unusedFintypeInType false in

/-- Independence number is preserved under graph isomorphism.
    This follows because isomorphisms bijectively map independent sets to independent sets. -/
theorem independenceNumber_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.indepNum = H.indepNum :=
  le_antisymm (indepNum_le_of_iso' f) (indepNum_le_of_iso' f.symm)

end SimpleGraph

namespace ShannonBounds

open SimpleGraph

variable {U V W : Type*}

/-- Adjacency in `strongPower G n` is
`f ≠ g ∧ ∀ i, f i = g i ∨ G.Adj (f i) (g i)`, which is decidable componentwise. -/
instance strongPower_adj_decidable {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n : ℕ) :
    DecidableRel (SimpleGraph.strongPower G n).Adj := fun f g => by
  change Decidable (f ≠ g ∧ ∀ i : Fin n, f i = g i ∨ G.Adj (f i) (g i))
  exact instDecidableAnd

/-- Associativity of the strong product as a graph isomorphism:
    `(A ⊠ B) ⊠ C ≃g A ⊠ (B ⊠ C)`. -/
def strongProduct_assoc_iso (A : SimpleGraph U) (B : SimpleGraph V) (C : SimpleGraph W) :
    (A ⊠ B) ⊠ C ≃g A ⊠ (B ⊠ C) where
  toEquiv := Equiv.prodAssoc U V W
  map_rel_iff' := by
    intro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
    simp only [strongProduct, Equiv.prodAssoc_apply, ne_eq, Prod.mk.injEq]
    tauto

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in

/-- The Shannon capacity Θ(G) = sup_{n≥1} α(G^⊠n)^(1/n) -/
noncomputable def shannonCapacity (G : SimpleGraph V) [Fintype V] : ℝ :=
  ⨆ n : ℕ, ((strongPower G (n + 1)).indepNum : ℝ) ^ (1 / (n + 1 : ℝ))

/-- The independence number is bounded by the number of vertices. -/
theorem independenceNumber_le_card (G : SimpleGraph V) [Fintype V] :
    G.indepNum ≤ Fintype.card V := by
  classical
  obtain ⟨S, hSmax⟩ := SimpleGraph.maximumIndepSet_exists (G := G)
  have hS_card : S.card = G.indepNum := by
    simpa using
      (SimpleGraph.maximumIndepSet_card_eq_indepNum (G := G) S hSmax)
  have hle : S.card ≤ Fintype.card V := by
    simpa using (Finset.card_le_univ (s := S))
  simpa [hS_card] using hle

set_option linter.unusedFintypeInType false in

/-- The Shannon capacity sequence is bounded above by the cardinality of the vertex set. -/
lemma shannonCapacity_bddAbove (G : SimpleGraph V) [Fintype V] :
    BddAbove (Set.range fun m =>
      ((strongPower G (m + 1)).indepNum : ℝ) ^ (1 / (m + 1 : ℝ))) := by
  use (Fintype.card V : ℝ)
  intro x ⟨m, hm⟩
  rw [← hm]
  have hexp_pos : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
  have hcard_pos : (0 : ℝ) ≤ Fintype.card V := by positivity
  have hindep_le : ((strongPower G (m + 1)).indepNum : ℝ) ≤
      (Fintype.card (Fin (m + 1) → V) : ℝ) := by
    exact_mod_cast independenceNumber_le_card (strongPower G (m + 1))
  have hcard_eq : Fintype.card (Fin (m + 1) → V) = (Fintype.card V) ^ (m + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  calc ((strongPower G (m + 1)).indepNum : ℝ) ^ (1 / (m + 1 : ℝ))
      ≤ (Fintype.card (Fin (m + 1) → V) : ℝ) ^ (1 / (m + 1 : ℝ)) := by
        apply Real.rpow_le_rpow (by positivity) hindep_le hexp_pos
    _ = ((Fintype.card V : ℝ) ^ (m + 1 : ℕ)) ^ (1 / (m + 1 : ℝ)) := by
        rw [hcard_eq]; norm_cast
    _ = (Fintype.card V : ℝ) ^ ((m + 1 : ℕ) * (1 / (m + 1 : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hcard_pos]
    _ = (Fintype.card V : ℝ) ^ (1 : ℝ) := by
        congr 1; push_cast; field_simp
    _ = Fintype.card V := Real.rpow_one _

/-- Lower bound: Shannon capacity is at least α(G^⊠n)^(1/n) for any n ≥ 1.
This follows directly from the definition of Shannon capacity as a supremum. -/
theorem shannonCapacity_ge_root (G : SimpleGraph V) [Fintype V] (n : ℕ) (hn : n ≥ 1) :
    shannonCapacity G ≥ ((strongPower G n).indepNum : ℝ) ^ (1 / (n : ℝ)) := by
  simp only [shannonCapacity]
  apply le_ciSup_of_le (shannonCapacity_bddAbove G) (n - 1)
  have h : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [h]
  simp only [← Nat.cast_add_one, h, le_refl]

end ShannonBounds
namespace ShannonBounds

variable {V : Type*} [DecidableEq V]

/-- `conflict G x y`: equal, or adjacent.  Non-confusability is its negation. -/
def conflict (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Prop :=
  x = y ∨ G.Adj x y

instance decidableConflict (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (conflict G) := fun x y => decidable_of_iff (x = y ∨ G.Adj x y) Iff.rfl

end ShannonBounds

namespace ShannonBounds

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two sets are separated when no vertex of one conflicts with a vertex of the other. -/
def Sep (G : SimpleGraph V) [DecidableRel G.Adj] (P Q : Finset V) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, ¬ conflict G x y

/-- A realisation of a separation system `sep` on the alphabet `A` by sets in `G`. -/
structure Realisation (A : Type*) [Fintype A] (sep : A → A → Bool)
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- the set attached to each letter -/
  P : A → Finset V
  hindep : ∀ a, G.IsIndepSet ↑(P a)
  hsep : ∀ a b, sep a b = true → Sep G (P a) (P b)

/-- The weight of a letter is the size of its set. -/
def Realisation.w {A : Type*} [Fintype A] {sep : A → A → Bool}
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : Realisation A sep G) (a : A) : ℕ :=
  (R.P a).card


variable {A : Type*} [Fintype A] [DecidableEq A] {sep : A → A → Bool}
  {G : SimpleGraph V} [DecidableRel G.Adj]
/-- An admissible substitution of arity `q`. -/
structure Subst (A : Type*) [Fintype A] (sep : A → A → Bool) (q : ℕ) where
  /-- the words replacing each letter -/
  T : A → Finset (Fin q → A)
  /-- distinct words of one letter are separated in a coordinate -/
  hin : ∀ a, ∀ x ∈ T a, ∀ y ∈ T a, x ≠ y → ∃ i, sep (x i) (y i) = true
  /-- words of separated letters are separated in a coordinate -/
  hcross : ∀ a b, sep a b = true → ∀ x ∈ T a, ∀ y ∈ T b, ∃ i, sep (x i) (y i) = true

/-- The componentwise strong product of the powers `G^(⊠ e i)`. -/
def familyStrongPower (G : SimpleGraph V) {q : ℕ} (e : Fin q → ℕ) :
    SimpleGraph ((i : Fin q) → Fin (e i) → V) where
  Adj f g := f ≠ g ∧ ∀ i, f i = g i ∨ (SimpleGraph.strongPower G (e i)).Adj (f i) (g i)
  symm := by
    intro f g ⟨hne, h⟩
    refine ⟨hne.symm, fun i => ?_⟩
    rcases h i with he | ha
    · exact Or.inl he.symm
    · exact Or.inr ha.symm
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Adjacency in a componentwise family of strong powers is decidable. -/
instance familyStrongPower_adj_decidable (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (e : Fin q → ℕ) : DecidableRel (familyStrongPower G e).Adj :=
  fun f g => by
    change Decidable (f ≠ g ∧ ∀ i, f i = g i ∨ (SimpleGraph.strongPower G (e i)).Adj (f i) (g i))
    exact instDecidableAnd

/-- Reindex one tuple of summed length as a dependent tuple of blocks. -/
def sumEquiv {q : ℕ} (e : Fin q → ℕ) (V : Type*) :
    (Fin (∑ i, e i) → V) ≃ ((i : Fin q) → Fin (e i) → V) :=
  (Equiv.piCongrLeft' (fun _ : Fin (∑ i, e i) => V) finSigmaFinEquiv.symm).trans
    (Equiv.piCurry fun _ _ => V)

/-- The same reindexing in the flattening direction. -/
def flattenSumEquiv {q : ℕ} (e : Fin q → ℕ) (V : Type*) :
    ((i : Fin q) → Fin (e i) → V) ≃ (Fin (∑ i, e i) → V) :=
  (sumEquiv e V).symm

omit [Fintype V] [DecidableEq V] in
@[simp] lemma sumEquiv_apply {q : ℕ} (e : Fin q → ℕ)
    (f : Fin (∑ i, e i) → V) (i : Fin q) (j : Fin (e i)) :
    sumEquiv e V f i j = f (finSigmaFinEquiv ⟨i, j⟩) := by
  rfl

/-- **Summed powers are componentwise powers.**  This is the heterogeneous analogue of
`strongPower_mul_iso`. -/
def strongPower_sum_iso (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (e : Fin q → ℕ) :
    SimpleGraph.strongPower G (∑ i, e i) ≃g familyStrongPower G e where
  toEquiv := sumEquiv e V
  map_rel_iff' := by
    intro f g
    show (_ ≠ _ ∧ ∀ i, _ = _ ∨ _) ↔ (f ≠ g ∧ ∀ k, _)
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨fun hfg => hne (by rw [hfg]), fun k => ?_⟩
      let p := finSigmaFinEquiv.symm k
      have hk : finSigmaFinEquiv p = k := finSigmaFinEquiv.apply_symm_apply k
      rcases p with ⟨i, j⟩
      subst k
      rcases h i with he | ha
      · left
        exact congrFun he j
      · exact ha.2 j
    · rintro ⟨hne, h⟩
      refine ⟨fun he => hne ((sumEquiv e V).injective he), fun i => ?_⟩
      by_cases he : sumEquiv e V f i = sumEquiv e V g i
      · exact Or.inl he
      · refine Or.inr ⟨he, fun j => ?_⟩
        simpa only [sumEquiv_apply] using h (finSigmaFinEquiv ⟨i, j⟩)

/-- Transport a realisation forward along a graph isomorphism. -/
def Realisation.mapIso {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (R : Realisation A sep G) (f : G ≃g H) :
    Realisation A sep H where
  P a := (R.P a).image f
  hindep := by
    intro a x hx y hy hne ha
    simp only [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact R.hindep a hx' hy' (fun he => hne (congrArg f he)) (f.map_rel_iff.mp ha)
  hsep := by
    intro a b hab x hx y hy hc
    simp only [Finset.mem_image] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    apply R.hsep a b hab x' hx' y' hy'
    rcases hc with he | ha
    · exact Or.inl (f.injective he)
    · exact Or.inr (f.map_rel_iff.mp ha)

@[simp] lemma Realisation.w_mapIso {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (R : Realisation A sep G) (f : G ≃g H) (a : A) :
    (R.mapIso f).w a = R.w a := by
  simp [Realisation.mapIso, Realisation.w, Finset.card_image_of_injective _ f.injective]
/-- The tuples realising a word when coordinate `i` has its own realisation. -/
def multiWordSet {q : ℕ} (e : Fin q → ℕ)
    (R : (i : Fin q) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    (x : Fin q → A) : Finset ((i : Fin q) → Fin (e i) → V) :=
  Fintype.piFinset (fun i => (R i).P (x i))

omit [DecidableEq A] in
lemma card_multiWordSet {q : ℕ} (e : Fin q → ℕ)
    (R : (i : Fin q) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    (x : Fin q → A) :
    (multiWordSet e R x).card = ∏ i, (R i).w (x i) := by
  simp [multiWordSet, Fintype.card_piFinset, Realisation.w]

omit [DecidableEq A] in
lemma isIndepSet_multiWordSet {q : ℕ} (e : Fin q → ℕ)
    (R : (i : Fin q) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    (x : Fin q → A) :
    (familyStrongPower G e).IsIndepSet ↑(multiWordSet e R x) := by
  intro f hf g hg hne hadj
  simp only [Finset.mem_coe, multiWordSet, Fintype.mem_piFinset] at hf hg
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rcases hadj.2 i with he | ha
  · exact hi he
  · exact (R i).hindep (x i) (hf i) (hg i) hi ha

omit [DecidableEq A] in
lemma sep_multiWordSet {q : ℕ} (e : Fin q → ℕ)
    (R : (i : Fin q) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    {x y : Fin q → A} (h : ∃ i, sep (x i) (y i) = true) :
    Sep (familyStrongPower G e) (multiWordSet e R x) (multiWordSet e R y) := by
  obtain ⟨i, hi⟩ := h
  intro f hf g hg hc
  simp only [multiWordSet, Fintype.mem_piFinset] at hf hg
  apply (R i).hsep _ _ hi (f i) (hf i) (g i) (hg i)
  rcases hc with he | ha
  · exact Or.inl (congrFun he i)
  · exact ha.2 i

/-- The union of heterogeneous word sets attached to a letter. -/
def multiSubstSet {q : ℕ} (e : Fin q → ℕ)
    (R : (i : Fin q) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    (S : Subst A sep q) (a : A) : Finset ((i : Fin q) → Fin (e i) → V) :=
  (S.T a).biUnion (multiWordSet e R)

lemma card_multiSubstSet {q : ℕ} (e : Fin q → ℕ)
    (R : (i : Fin q) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    (S : Subst A sep q) (a : A) :
    (multiSubstSet e R S a).card = ∑ x ∈ S.T a, ∏ i, (R i).w (x i) := by
  have hd : ∀ x ∈ S.T a, ∀ y ∈ S.T a, x ≠ y →
      Disjoint (multiWordSet e R x) (multiWordSet e R y) := by
    intro x hx y hy hne
    rw [Finset.disjoint_left]
    intro f hf hf'
    exact sep_multiWordSet e R (S.hin a x hx y hy hne) f hf f hf' (Or.inl rfl)
  rw [multiSubstSet, Finset.card_biUnion hd]
  exact Finset.sum_congr rfl fun x _ => card_multiWordSet e R x

/-- The multilinear substitution, before flattening the dependent blocks. -/
def Realisation.multiSubstFamily {q : ℕ} (e : Fin q → ℕ)
    (R : (i : Fin q) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    (S : Subst A sep q) : Realisation A sep (familyStrongPower G e) where
  P := multiSubstSet e R S
  hindep := by
    intro a f hf g hg hne hadj
    simp only [Finset.mem_coe, multiSubstSet, Finset.mem_biUnion] at hf hg
    obtain ⟨x, hx, hfx⟩ := hf
    obtain ⟨y, hy, hgy⟩ := hg
    by_cases hxy : x = y
    · subst hxy
      exact isIndepSet_multiWordSet e R x hfx hgy hne hadj
    · exact sep_multiWordSet e R (S.hin a x hx y hy hxy) f hfx g hgy (Or.inr hadj)
  hsep := by
    intro a b hab f hf g hg hc
    simp only [multiSubstSet, Finset.mem_biUnion] at hf hg
    obtain ⟨x, hx, hfx⟩ := hf
    obtain ⟨y, hy, hgy⟩ := hg
    exact sep_multiWordSet e R (S.hcross a b hab x hx y hy) f hfx g hgy hc

/-- **The multilinear substitution step.**  Coordinate `i` uses the realisation `R i`, and
the resulting exponent is the sum of the child exponents. -/
def Realisation.multiSubst {q : ℕ} (e : Fin q → ℕ)
    (R : (i : Fin q) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    (S : Subst A sep q) : Realisation A sep (SimpleGraph.strongPower G (∑ i, e i)) :=
  (Realisation.multiSubstFamily e R S).mapIso (strongPower_sum_iso G e).symm

@[simp] lemma w_multiSubst {q : ℕ} (e : Fin q → ℕ)
    (R : (i : Fin q) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    (S : Subst A sep q) (a : A) :
    (Realisation.multiSubst e R S).w a = ∑ x ∈ S.T a, ∏ i, (R i).w (x i) := by
  rw [Realisation.multiSubst, Realisation.w_mapIso]
  exact card_multiSubstSet e R S a
/-- A terminal code: a set of words that are pairwise separated in some coordinate. -/
structure Code (A : Type*) [Fintype A] (sep : A → A → Bool) (r : ℕ) where
  /-- the words of the code -/
  C : Finset (Fin r → A)
  hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i, sep (x i) (y i) = true

def multiCodeSet {r : ℕ} (e : Fin r → ℕ)
    (R : (i : Fin r) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    (K : Code A sep r) : Finset ((i : Fin r) → Fin (e i) → V) :=
  K.C.biUnion (multiWordSet e R)

/-- The heterogeneous terminal count. -/
lemma card_multiCodeSet {r : ℕ} (e : Fin r → ℕ)
    (R : (i : Fin r) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    (K : Code A sep r) :
    (multiCodeSet e R K).card = ∑ x ∈ K.C, ∏ i, (R i).w (x i) := by
  have hd : ∀ x ∈ K.C, ∀ y ∈ K.C, x ≠ y →
      Disjoint (multiWordSet e R x) (multiWordSet e R y) := by
    intro x hx y hy hne
    rw [Finset.disjoint_left]
    intro f hf hf'
    exact sep_multiWordSet e R (K.hsep x hx y hy hne) f hf f hf' (Or.inl rfl)
  rw [multiCodeSet, Finset.card_biUnion hd]
  exact Finset.sum_congr rfl fun x _ => card_multiWordSet e R x

/-- The heterogeneous terminal set is independent in the componentwise product. -/
lemma isIndepSet_multiCodeSet {r : ℕ} (e : Fin r → ℕ)
    (R : (i : Fin r) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    (K : Code A sep r) :
    (familyStrongPower G e).IsIndepSet ↑(multiCodeSet e R K) := by
  intro f hf g hg hne hadj
  simp only [Finset.mem_coe, multiCodeSet, Finset.mem_biUnion] at hf hg
  obtain ⟨x, hx, hfx⟩ := hf
  obtain ⟨y, hy, hgy⟩ := hg
  by_cases hxy : x = y
  · subst hxy
    exact isIndepSet_multiWordSet e R x hfx hgy hne hadj
  · exact sep_multiWordSet e R (K.hsep x hx y hy hxy) f hfx g hgy (Or.inr hadj)


/-- An isomorphism carries independent sets backwards. -/
lemma isIndepSet_image_symm {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) {s : Finset W} (hs : H.IsIndepSet ↑s) :
    G.IsIndepSet ↑(s.image e.symm) := by
  intro f hf g hg hne hadj
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hf hg
  obtain ⟨f', hf', rfl⟩ := hf
  obtain ⟨g', hg', rfl⟩ := hg
  refine hs hf' hg' (fun h => hne (by rw [h])) ?_
  simpa using e.map_rel_iff.2 hadj

/-- A lower bound on the independence number transfers backwards along an isomorphism. -/
lemma le_indepNum_of_iso {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) {n : ℕ} {s : Finset W}
    (hs : H.IsIndepSet ↑s) (hn : n ≤ s.card) : n ≤ G.indepNum :=
  le_trans (le_trans hn (le_of_eq (Finset.card_image_of_injective _ e.symm.injective).symm))
    (SimpleGraph.IsIndepSet.card_le_indepNum (isIndepSet_image_symm e hs))

/-- **The heterogeneous terminal step.**  Coordinate `i` of a code uses `R i`, so the
resulting strong-power exponent is the sum of the coordinate exponents. -/
theorem le_indepNum_multiCode {r : ℕ} (e : Fin r → ℕ)
    (R : (i : Fin r) → Realisation A sep (SimpleGraph.strongPower G (e i)))
    (K : Code A sep r) :
    (∑ x ∈ K.C, ∏ i, (R i).w (x i)) ≤
      (SimpleGraph.strongPower G (∑ i, e i)).indepNum :=
  le_indepNum_of_iso (strongPower_sum_iso G e)
    (isIndepSet_multiCodeSet e R K) (le_of_eq (card_multiCodeSet e R K).symm)
end ShannonBounds
namespace ShannonBounds

/-- The seven letters. -/
inductive Letter | B | N | A | D | O | H | V
  deriving DecidableEq, Fintype, Repr

namespace Letter

/-- The separation table.  It is symmetric and irreflexive, which `sep_symm` and
`sep_irrefl` below record. -/
def sep : Letter → Letter → Bool
  | B, O => true | B, H => true | B, V => true
  | N, A => true | N, D => true | N, O => true | N, H => true | N, V => true
  | A, N => true | A, D => true | A, H => true
  | D, N => true | D, A => true | D, V => true
  | O, B => true | O, N => true
  | H, B => true | H, N => true | H, A => true
  | V, B => true | V, N => true | V, D => true
  | _, _ => false

lemma sep_symm (a b : Letter) : sep a b = sep b a := by cases a <;> cases b <;> rfl

lemma sep_irrefl (a : Letter) : sep a a = false := by cases a <;> rfl

end Letter
end ShannonBounds
