# Written on the Wall II Conjecture 22 Disproof in Lean 4

Formalization in Lean 4 (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of the disproof of **Written on the Wall II Conjecture 22** (`WrittenOnTheWallII.GraphConjecture22.conjecture22`), matching the statement in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture22.lean).

## Theorem

```lean
theorem WrittenOnTheWallII.GraphConjecture22.conjecture22 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉
```

## Proof Overview

We construct the 42-vertex connected graph $G$ on `Fin 42` in which $\{2, \dots, 6\}$ forms a $K_5$, vertex $0$ is adjacent to $\{2, \dots, 6\}$, vertex $1$ is adjacent to $\{7, \dots, 11\}$, and each vertex $12 + j$ ($0 \le j \le 29$) is adjacent to $2 + (j \bmod 5)$ and $7 + (j \bmod 5)$.

1. **Exact distance certification**: Distances depend only on the 5 symmetry classes and modulo-5 index equality. A 1-Lipschitz check on symmetry classes and an explicit geodesic step function certify `G.dist u v = distMat u v` and connectedness.
2. **Periphery and average distances**: `G.ediam = 4` with periphery $B = \{0, 1\}$. The ordered positive-distance sum from $B$ is $168$ over $82$ pairs ($\mathrm{dist}_{\mathrm{avg}}(B, V) = 84/41$, giving $\lceil 2\,\mathrm{dist}_{\mathrm{avg}}(B, V)\rceil \le 5$), while the total distance sum is $4308$ over $42 \cdot 41 = 1722$ ordered distinct pairs ($\mathrm{dist}_{\mathrm{avg}}(V) = 718/287$, giving $\lceil 2\,\mathrm{dist}_{\mathrm{avg}}(V)\rceil \ge 6$).

## References

- Ermelinda DeLaViña, *Written on the Wall II (Conjectures of Graffiti.pc)*, Conjecture 22.
- `google-deepmind/formal-conjectures`, `FormalConjectures/WrittenOnTheWallII/GraphConjecture22.lean`.

## Verification

```bash
lake build
```

- `Solution.lean`: 0 errors, 0 warnings, 0 `sorry`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `pp.all` signature and shared-definition comparison between `Challenge` and `Solution`: 0 diff.

## Contributions

洪浩淼 (Hong Haomiao)

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.
