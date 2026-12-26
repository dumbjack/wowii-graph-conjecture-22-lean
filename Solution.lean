/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

/-- Average distance of `G`. -/
noncomputable def averageDistance (G : SimpleGraph α) : ℝ :=
  if Fintype.card α > 1 then
    (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) /
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))
  else
    0

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture22

open SimpleGraph

/-! ### 42-vertex counterexample -/

private def vType (u : Fin 42) : Fin 5 :=
  if u.val = 0 then 0
  else if u.val = 1 then 1
  else if u.val < 7 then 2
  else if u.val < 12 then 3
  else 4

private def vIdx (u : Fin 42) : Fin 5 :=
  if _h1 : u.val < 2 then 0
  else if _h2 : u.val < 7 then ⟨u.val - 2, by omega⟩
  else if _h3 : u.val < 12 then ⟨u.val - 7, by omega⟩
  else ⟨(u.val - 12) % 5, Nat.mod_lt _ (by omega)⟩

private def adjType (tu tv : Fin 5) (same : Bool) : Bool :=
  let a := min tu.val tv.val
  let b := max tu.val tv.val
  match a, b with
  | 0, 2 => true
  | 1, 3 => true
  | 2, 2 => true
  | 2, 4 => same
  | 3, 4 => same
  | _, _ => false

private def counterAdjBool (u v : Fin 42) : Bool :=
  (u != v) && adjType (vType u) (vType v) (vIdx u == vIdx v)

private def counterAdj (u v : Fin 42) : Prop :=
  counterAdjBool u v = true

private instance : DecidableRel counterAdj :=
  fun u v => inferInstanceAs (Decidable (counterAdjBool u v = true))

private lemma counterAdj_symm : Std.Symm counterAdj :=
  ⟨by decide⟩

private lemma counterAdj_loopless : Std.Irrefl counterAdj :=
  ⟨fun u h => by simp [counterAdj, counterAdjBool] at h⟩

private def counterGraph : SimpleGraph (Fin 42) where
  Adj := counterAdj
  symm := counterAdj_symm
  loopless := counterAdj_loopless

private instance : DecidableRel counterGraph.Adj :=
  inferInstanceAs (DecidableRel counterAdj)

/-! ### Exact distance certification via symmetry classes -/

private def distType (tu tv : Fin 5) (same : Bool) : ℕ :=
  let a := min tu.val tv.val
  let b := max tu.val tv.val
  match a, b with
  | 0, 0 => 0
  | 0, 1 => 4
  | 0, 2 => 1
  | 0, 3 => 3
  | 0, 4 => 2
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 1
  | 1, 4 => 2
  | 2, 2 => 1
  | 2, 3 => if same then 2 else 3
  | 2, 4 => if same then 1 else 2
  | 3, 3 => 2
  | 3, 4 => if same then 1 else 3
  | _, _ => if same then 2 else 3

private def distMat (u v : Fin 42) : ℕ :=
  if u = v then 0 else distType (vType u) (vType v) (vIdx u == vIdx v)

private lemma distType_lip :
    ∀ tu tv tw : Fin 5, ∀ iu iv iw : Fin 3,
      adjType tu tv (iu == iv) = true →
      distType tu tw (iu == iw) ≤ distType tv tw (iv == iw) + 1 := by
  decide

private lemma idx_triple (a b c : Fin 5) :
    ∃ x y z : Fin 3,
      (a == b) = (x == y) ∧ (a == c) = (x == z) ∧ (b == c) = (y == z) := by
  decide +revert

private lemma distMat_lip (u v w : Fin 42) (h : counterGraph.Adj u v) :
    distMat u w ≤ distMat v w + 1 := by
  have hadj : adjType (vType u) (vType v) (vIdx u == vIdx v) = true :=
    (Bool.and_eq_true _ _ |>.mp h).2
  by_cases huw : u = w
  · subst huw; simp [distMat]
  by_cases hvw : v = w
  · subst hvw
    have hd : distType (vType u) (vType v) (vIdx u == vIdx v) ≤ 1 := by
      have h1 : ∀ tu tv : Fin 5, ∀ b : Bool, adjType tu tv b = true → distType tu tv b ≤ 1 := by
        decide
      exact h1 _ _ _ hadj
    simpa [distMat, huw] using hd
  simp only [distMat, huw, hvw, ↓reduceIte]
  obtain ⟨iu, iv, iw, huv, huw', hvw'⟩ := idx_triple (vIdx u) (vIdx v) (vIdx w)
  rw [huv] at hadj
  rw [huw', hvw']
  exact distType_lip (vType u) (vType v) (vType w) iu iv iw hadj

private def nextStep (u v : Fin 42) : Fin 42 :=
  let tu := (vType u).val
  let iu := (vIdx u).val
  let tv := (vType v).val
  let iv := (vIdx v).val
  if counterAdjBool u v then v
  else if tu = 0 then ⟨2 + iv, by omega⟩
  else if tu = 1 then ⟨7 + iv, by omega⟩
  else if tu = 2 then
    if tv = 1 ∨ (tv = 3 ∧ iu = iv) then ⟨12 + iu, by omega⟩
    else ⟨2 + iv, by omega⟩
  else if tu = 3 then
    if tv = 0 ∨ tv = 2 ∨ (tv = 4 ∧ iu = iv) then ⟨12 + iu, by omega⟩
    else 1
  else
    if tv = 1 ∨ tv = 3 then ⟨7 + iu, by omega⟩
    else ⟨2 + iu, by omega⟩

private lemma nextStep_spec :
    ∀ u v : Fin 42, u ≠ v →
      counterAdjBool u (nextStep u v) = true ∧ distMat (nextStep u v) v + 1 = distMat u v := by
  decide

private lemma distMat_le_length {u v : Fin 42} (p : counterGraph.Walk u v) :
    distMat u v ≤ p.length := by
  induction p with
  | nil => simp [distMat]
  | @cons a b c hab p ih =>
    have hlip := distMat_lip a b c hab
    simp only [Walk.length_cons]
    omega

private lemma exists_walk_distMat :
    ∀ d : ℕ, ∀ u v : Fin 42, distMat u v = d →
      ∃ p : counterGraph.Walk u v, p.length = d
  | 0, u, v, h => by
    have huv : u = v := by
      by_contra hne
      have hpos : ∀ a b : Fin 42, a ≠ b → 0 < distMat a b := by decide
      have := hpos u v hne
      omega
    subst huv
    exact ⟨.nil, rfl⟩
  | d + 1, u, v, h => by
    have hne : u ≠ v := by
      rintro rfl
      simp [distMat] at h
    have ⟨hadj, hstep⟩ := nextStep_spec u v hne
    have hadj' : counterGraph.Adj u (nextStep u v) := hadj
    have hdist : distMat (nextStep u v) v = d := by omega
    obtain ⟨p, hp⟩ := exists_walk_distMat d (nextStep u v) v hdist
    exact ⟨.cons hadj' p, by simp [hp]⟩

private lemma counterGraph_connected : counterGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, _⟩ := exists_walk_distMat (distMat u v) u v rfl
  exact ⟨p⟩

private lemma counterGraph_dist_eq (u v : Fin 42) :
    counterGraph.dist u v = distMat u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_distMat (distMat u v) u v rfl
    exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := counterGraph_connected.exists_walk_length_eq_dist u v
    exact hp ▸ distMat_le_length p

private lemma counterGraph_edist_eq (u v : Fin 42) :
    counterGraph.edist u v = (distMat u v : ℕ∞) := by
  rw [← (counterGraph_connected.preconnected u v).coe_dist_eq_edist, counterGraph_dist_eq]

private lemma eccent_eq_four_of_mem (u : Fin 42) (hu : u = 0 ∨ u = 1) :
    counterGraph.eccent u = (4 : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    rw [counterGraph_edist_eq]
    have hle : ∀ a b : Fin 42, distMat a b ≤ 4 := by decide
    exact_mod_cast hle u v
  · rcases hu with rfl | rfl
    · have h4 : counterGraph.edist 0 1 = (4 : ℕ∞) := by rw [counterGraph_edist_eq]; rfl
      rw [← h4]
      exact SimpleGraph.edist_le_eccent
    · have h4 : counterGraph.edist 1 0 = (4 : ℕ∞) := by rw [counterGraph_edist_eq]; rfl
      rw [← h4]
      exact SimpleGraph.edist_le_eccent

private lemma eccent_le_three_of_not_mem (u : Fin 42) (h0 : u ≠ 0) (h1 : u ≠ 1) :
    counterGraph.eccent u ≤ (3 : ℕ∞) := by
  rw [SimpleGraph.eccent_le_iff]
  intro v
  rw [counterGraph_edist_eq]
  have hle : ∀ a b : Fin 42, a ≠ 0 → a ≠ 1 → distMat a b ≤ 3 := by decide
  exact_mod_cast hle u v h0 h1

private lemma counterGraph_ediam : counterGraph.ediam = (4 : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    rw [counterGraph_edist_eq]
    have hle : ∀ a b : Fin 42, distMat a b ≤ 4 := by decide
    exact_mod_cast hle u v
  · have h4 : counterGraph.edist 0 1 = (4 : ℕ∞) := by rw [counterGraph_edist_eq]; rfl
    rw [← h4]
    exact SimpleGraph.edist_le_ediam

private lemma mem_maxEccentricityVertices_iff (u : Fin 42) :
    u ∈ counterGraph.maxEccentricityVertices ↔ u = 0 ∨ u = 1 := by
  simp only [SimpleGraph.maxEccentricityVertices, Set.mem_ofPred_eq, counterGraph_ediam]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hle := eccent_le_three_of_not_mem u hnot.1 hnot.2
    rw [h] at hle
    exact absurd hle (by decide)
  · exact eccent_eq_four_of_mem u

open scoped Classical in
/--
WOWII Conjecture 22 claims that for a simple connected graph $G$,
$$\left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(B, V) \right\rceil \ge
\left\lceil 2 \, \mathrm{dist}_{\mathrm{avg}}(V) \right\rceil,$$
where $B$ is the periphery (the vertices of largest eccentricity),
$\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the positive distances $d(b, v)$ over ordered
pairs with $b \in B$, and $\mathrm{dist}_{\mathrm{avg}}(V)$ is the average distance between two
distinct vertices.

The claim is false.
-/
theorem conjecture22 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉ := by
  intro hall
  have hspec := hall (Fin 42) counterGraph counterGraph_connected
  dsimp only at hspec
  set B := Finset.univ.filter fun v => v ∈ counterGraph.maxEccentricityVertices
  set PB := (B ×ˢ (Finset.univ : Finset (Fin 42))).filter fun p => 0 < counterGraph.dist p.1 p.2
  have hB : B = ({0, 1} : Finset (Fin 42)) := by
    ext v
    simp [B, mem_maxEccentricityVertices_iff]
  have hPB : PB = (({0, 1} : Finset (Fin 42)) ×ˢ (Finset.univ : Finset (Fin 42))).filter
      fun p => 0 < distMat p.1 p.2 := by
    ext p
    simp [PB, hB, counterGraph_dist_eq]
  have hPB_card : PB.card = 82 := by
    rw [hPB]
    decide
  have hPB_sum_nat : (∑ p ∈ PB, counterGraph.dist p.1 p.2) = 168 := by
    have h1 : (∑ p ∈ PB, counterGraph.dist p.1 p.2) = ∑ p ∈ PB, distMat p.1 p.2 :=
      Finset.sum_congr rfl fun p _ => counterGraph_dist_eq p.1 p.2
    rw [h1, hPB]
    decide
  have hPB_sum : (∑ p ∈ PB, (counterGraph.dist p.1 p.2 : ℝ)) = 168 := by
    rw [← Nat.cast_sum, hPB_sum_nat]
    norm_num
  have hAll_nat : (∑ u : Fin 42, ∑ v : Fin 42, counterGraph.dist u v) = 4308 := by
    have h1 : (∑ u : Fin 42, ∑ v : Fin 42, counterGraph.dist u v) =
        ∑ u : Fin 42, ∑ v : Fin 42, distMat u v :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => counterGraph_dist_eq u v
    rw [h1]
    decide
  have hAll_real : (∑ u : Fin 42, ∑ v : Fin 42, (counterGraph.dist u v : ℝ)) = 4308 := by
    have h1 : (∑ u : Fin 42, ∑ v : Fin 42, (counterGraph.dist u v : ℝ)) =
        ((∑ u : Fin 42, ∑ v : Fin 42, counterGraph.dist u v : ℕ) : ℝ) := by
      simp only [Nat.cast_sum]
    rw [h1, hAll_nat]
    norm_num
  have havgV : counterGraph.averageDistance = 4308 / 1722 := by
    unfold SimpleGraph.averageDistance
    simp only [hAll_real, Fintype.card_fin]
    norm_num
  have hceilB : ⌈2 * ((∑ p ∈ PB, (counterGraph.dist p.1 p.2 : ℝ)) / PB.card)⌉ ≤ (5 : ℤ) := by
    rw [hPB_sum, hPB_card]
    exact Int.ceil_le.mpr (by norm_num)
  have hceilV : (6 : ℤ) ≤ ⌈2 * counterGraph.averageDistance⌉ := by
    rw [havgV]
    have hlt : (5 : ℝ) < 2 * (4308 / 1722 : ℝ) := by norm_num
    have hlt' : (5 : ℤ) < ⌈2 * (4308 / 1722 : ℝ)⌉ := Int.lt_ceil.mpr (by exact_mod_cast hlt)
    omega
  omega

end WrittenOnTheWallII.GraphConjecture22
