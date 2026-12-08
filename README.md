# The free group has infinite periodic asymptotic dimension (Lean 4 + Mathlib)

Author: Jessica Liu, CUNY Graduate Center. License: Apache 2.0.

The accompanying note (AI-generated): aiXiv:2612.02575, https://aixiv.online/abs/2612.02575.

This repository is a Lean 4 formalisation of the main result of the AI-generated note "Groups of finite periodic
asymptotic dimension are amenable; in particular the free group has infinite periodic asymptotic dimension".
The note answers a published open question: Conjecture 9.12 of L. Poirier and V. Salo, *Contractible subshifts*
(arXiv:2401.16774), and question Q58004875 on V. Salo's list of open problems.

## The theorem in plain words

**Main theorem.** Let G be a group with a finite generating set. If G has finite periodic asymptotic dimension,
then G is amenable.

**Corollary.** For every n ≥ 2, the free group of rank n has infinite periodic asymptotic dimension, whichever
finite generating set is used. This confirms Conjecture 9.12 of Poirier–Salo for free groups of finite rank. For
n = 2 it answers Q58004875.

The fact that free groups of rank at least 2 are not amenable is also proved here, from scratch.

## Definitions

The definitions are taken from Section 2 of the source note. That section restates Poirier–Salo's Definitions 6.1
and 6.2. In this formalisation they were not compared against the paper itself.

- **Word metric.** G has a finite generating family P (Mathlib's `Group.Generators G ι` with `ι` finite). The
  distance is the left-invariant word metric d(a, b) = |a⁻¹b|, using Mathlib's `wordLength`.
- **Colouring.** A colouring is a map x : G → {0, …, n−1}. The group acts on colourings by (g·x)(h) = x(g⁻¹h).
- **Periodic colouring.** A colouring is periodic if its orbit under this action is finite.
- **Monochromatic r-component.** Fix a colouring and r. Two points are adjacent if they have the same colour and
  are at distance at most r. The monochromatic r-component of a point a is the set of points reachable from a by
  a chain of adjacent points.
- **Periodic asymptotic dimension.** pdim(G) ≤ d means: for every r there are m and a periodic colouring with
  d + 1 colours whose monochromatic r-components all have at most m elements. pdim(G) is the least such d, and
  it is ∞ if there is none.
- **Amenable.** We use Reiter's criterion, as the note does. Mathlib has no definition of amenability for
  discrete groups. The criterion: for every finite E ⊆ G and every ε > 0 there is a finitely supported
  probability vector ν on G with Σ_g |ν(s⁻¹g) − ν(g)| ≤ ε for all s ∈ E. That this criterion is equivalent to
  other definitions of amenability is a classical fact, not formalised here. It does not affect the free-group
  corollary, because the failure of Reiter's criterion for free groups is proved directly.

## Statement code (`Pdim/Statement.lean`, frozen)

```lean
variable {G : Type*} [Group G] {ι : Type*}

noncomputable def wordDist (P : Group.Generators G ι) (a b : G) : ℕ :=
  P.wordLength (a⁻¹ * b)

def MonoAdj {n : ℕ} (P : Group.Generators G ι) (x : G → Fin n) (r : ℕ) (a b : G) : Prop :=
  x a = x b ∧ wordDist P a b ≤ r

def monoComponent {n : ℕ} (P : Group.Generators G ι) (x : G → Fin n) (r : ℕ) (a : G) : Set G :=
  {b | Relation.ReflTransGen (MonoAdj P x r) a b}

def IsPeriodic {n : ℕ} (x : G → Fin n) : Prop :=
  (Set.range fun g : G => fun h : G => x (g⁻¹ * h)).Finite

def PdimLE (P : Group.Generators G ι) (d : ℕ) : Prop :=
  ∀ r : ℕ, ∃ m : ℕ, ∃ x : G → Fin (d + 1),
    IsPeriodic x ∧ ∀ a : G, (monoComponent P x r a).encard ≤ m

noncomputable def pdim (P : Group.Generators G ι) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : PdimLE P d), (d : ℕ∞)

def ReiterCondition (G : Type*) [Group G] : Prop :=
  ∀ (E : Finset G) (ε : ℝ), 0 < ε → ∃ ν : G → ℝ,
    (∀ g, 0 ≤ ν g) ∧ (Function.support ν).Finite ∧ ∑' g, ν g = 1 ∧
      ∀ s ∈ E, ∑' g, |ν (s⁻¹ * g) - ν g| ≤ ε

def MainClaim : Prop :=
  ∀ (G : Type) [Group G] (ι : Type) [Finite ι] (P : Group.Generators G ι),
    pdim P < ⊤ → ReiterCondition G

def FreeGroupNotAmenableClaim : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ ReiterCondition (FreeGroup (Fin n))

def FreeGroupClaim : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (ι : Type) [Finite ι] (P : Group.Generators (FreeGroup (Fin n)) ι),
    pdim P = ⊤
```

The proved theorems are `Pdim.mainClaim : MainClaim`, `Pdim.freeGroupClaim : FreeGroupClaim` and
`Pdim.freeGroupNotAmenableClaim : FreeGroupNotAmenableClaim`. `Axioms.lean` checks them against the frozen
statements by type.

## Hypotheses

None. Nothing is assumed: there are no extra hypotheses and no `axiom` declarations. Both the main theorem and
the non-amenability of free groups are proved from Mathlib.

## How to check

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1` (see `lean-toolchain` and `lake-manifest.json`).

```
lake build
lake env lean Axioms.lean
```

The build completes with no errors, no `sorry` and no `native_decide`. The only messages are Lake's notes that
`import Mathlib` could use the module system. `Axioms.lean` prints only the standard axioms:

```
'Pdim.mainClaim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pdim.freeGroupClaim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pdim.freeGroupNotAmenableClaim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pdim.pdim_eq_zero_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof structure

| File | Content |
|---|---|
| `Pdim/Statement.lean` | Frozen definitions and claims. |
| `Pdim/Basic.lean` | Word-metric balls are finite. A periodic colouring is invariant under its stabiliser, which has finite index (orbit–stabiliser). Components form an equivalence relation, have constant colour, and are moved to components by the stabiliser. |
| `Pdim/Bump.lean` | Step 1 (partition of unity), without normalising. Take the colouring at scale 2R. For each component C, the bump f_C(g) = max(0, R − d(g, C)) is 1-Lipschitz, and f_{C(g)}(g) = R. Two same-coloured components seen from one point (both bumps positive) coincide. Spreading each bump uniformly over its component gives weights w(g, a) with Σ_a \|w(g, a) − w(gs, a)\| ≤ 2(d+1)\|s\|. |
| `Pdim/Main.lean` | Steps 2–3. The vector μ_g(h) = w(g, gh) depends only on the coset of g modulo the stabiliser. Sum it over coset representatives, then normalise once. Mass ≥ [G:H]·R and variation ≤ [G:H]·2(d+1)\|s\|, so ν is (2(d+1)\|s\|/R)-invariant. Choose R large. Proofs of `mainClaim` and `freeGroupClaim`. |
| `Pdim/FreeGroup.lean` | F_n (n ≥ 2) fails Reiter's condition: the paradoxical decomposition by the first letter of the reduced word. |
| `Pdim/Sanity.lean` | Non-vacuity checks. Finite groups have pdim = 0, so `PdimLE` is satisfiable. F_2 has a finite generating family, so `freeGroupClaim` applies to the standard generators. |
| `Axioms.lean` | `#print axioms` and type checks against the frozen claims. |

## Deviations from the note

- **Radius.** The radius r ranges over ℕ, not over positive reals. Word distances are integers, so "for every
  real r > 0" and "for every natural r" give the same notion. The case r = 0 is harmless, because it is implied
  by r = 1.
- **Normalisation and constant.** The note normalises the partition of unity at each point and gets the bound
  8(d+1)|s|/r. The formal proof sums unnormalised bumps (height R, colouring scale 2R) and normalises once at the
  end. The bound is 2(d+1)|s|/R. The mechanism is the same.
- **Averaging.** The note averages over right cosets of the normal core of the stabiliser. The formal proof
  averages over cosets of the stabiliser itself, indexed through left cosets via g ↦ g⁻¹. No normality is
  needed.
- **Universes.** The frozen claims quantify over `G : Type` and `ι : Type`. The underlying theorem
  `reiter_of_pdimLE` holds in every universe.
- **Hypotheses used.** As the note remarks, only finiteness of the components is used, not the uniform bound m.

## Not covered

The note's statement "pdim(G) = ∞ for every finitely generated non-amenable group" is covered, with non-amenable
meaning that Reiter's criterion fails. It is the contrapositive of `MainClaim`. What is missing is only the step
"contains F₂ ⇒ fails Reiter's criterion":

- The extension to every finitely generated group containing a nonabelian free subgroup, for example BS(m, n)
  with 1 < m ≤ n. This needs Reiter's condition to pass to subgroups, which is not formalised.
- Free groups of infinite rank. Poirier–Salo also define periodic asymptotic dimension for countable groups, so their Conjecture 9.12 may be read as including these; this formalization covers finite rank only.
- The second proof of the note, via box spaces (pdim(G) = asdim of the box space for residually finite G).

## The paper

The accompanying AI-generated note is in `paper/` (`pdim-free-group-infinite.pdf`, LaTeX source `pdim-free-group-infinite.tex`); it is the version posted as aiXiv:2612.02575 v1 (https://aixiv.online/abs/2612.02575).

## Use of generative AI

The mathematics of the source note was produced by Claude (Anthropic) research agents. It was checked by AI
referees and not by a human expert. This Lean formalisation, including the formal statement, was written by a
Claude agent. The Lean kernel checks the proofs. The faithfulness of the definitions in `Pdim/Statement.lean` to
Poirier–Salo's definitions has been checked only by AI. Readers should check the statement file themselves; it is
short.
