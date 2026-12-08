import Mathlib

/-!
# Statement (frozen)

Definitions follow Poirier–Salo, *Contractible subshifts* (arXiv:2401.16774), Definitions 6.1 and 6.2.

* `G` is a group with a finite generating family `P` (Mathlib's `Group.Generators G ι` with `ι` finite).
  The word length is `P.wordLength`, and the distance is the left-invariant word metric
  `d(a, b) = |a⁻¹ b|`.
* A colouring is a map `x : G → Fin n`. The group acts on colourings by `(g · x)_h = x_{g⁻¹ h}`.
* For a colouring `x` and a radius `r`, two points are *adjacent* if they have the same colour and are at
  distance at most `r`. The *monochromatic `r`-component* of `a` is the set of points reachable from `a` by
  a chain of adjacent points.
* A colouring is *periodic* if its orbit under the action is finite.
* `pdim P` is the least `d` such that for every `r` there are `m` and a periodic colouring with `d + 1`
  colours all of whose monochromatic `r`-components have at most `m` elements. It is `⊤` if there is no
  such `d`.
* *Amenable* is taken in the sense of Reiter's criterion (as in the source note). For every finite
  `E ⊆ G` and `ε > 0` there is a finitely supported probability vector `ν` on `G` with
  `‖s · ν − ν‖₁ ≤ ε` for all `s ∈ E`, where `(s · ν)(g) = ν(s⁻¹ g)`.
-/

namespace Pdim

variable {G : Type*} [Group G] {ι : Type*}

/-- Left-invariant word distance `d(a, b) = |a⁻¹ b|`. -/
noncomputable def wordDist (P : Group.Generators G ι) (a b : G) : ℕ :=
  P.wordLength (a⁻¹ * b)

/-- `a` and `b` have the same colour and are at word distance at most `r`. -/
def MonoAdj {n : ℕ} (P : Group.Generators G ι) (x : G → Fin n) (r : ℕ) (a b : G) : Prop :=
  x a = x b ∧ wordDist P a b ≤ r

/-- The monochromatic `r`-component of `a`: the points reachable from `a` by a chain of
monochromatic steps of length at most `r`. -/
def monoComponent {n : ℕ} (P : Group.Generators G ι) (x : G → Fin n) (r : ℕ) (a : G) : Set G :=
  {b | Relation.ReflTransGen (MonoAdj P x r) a b}

/-- A colouring is periodic if its orbit `{g · x : g ∈ G}`, with `(g · x)_h = x_{g⁻¹ h}`, is finite. -/
def IsPeriodic {n : ℕ} (x : G → Fin n) : Prop :=
  (Set.range fun g : G => fun h : G => x (g⁻¹ * h)).Finite

/-- `pdim(G) ≤ d`: for every `r` there are `m` and a periodic colouring with `d + 1` colours
whose monochromatic `r`-components all have at most `m` elements. -/
def PdimLE (P : Group.Generators G ι) (d : ℕ) : Prop :=
  ∀ r : ℕ, ∃ m : ℕ, ∃ x : G → Fin (d + 1),
    IsPeriodic x ∧ ∀ a : G, (monoComponent P x r a).encard ≤ m

/-- The periodic asymptotic dimension, the infimum of all `d` with `pdim ≤ d` (`⊤` if none). -/
noncomputable def pdim (P : Group.Generators G ι) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : PdimLE P d), (d : ℕ∞)

/-- Reiter's criterion for amenability. -/
def ReiterCondition (G : Type*) [Group G] : Prop :=
  ∀ (E : Finset G) (ε : ℝ), 0 < ε → ∃ ν : G → ℝ,
    (∀ g, 0 ≤ ν g) ∧ (Function.support ν).Finite ∧ ∑' g, ν g = 1 ∧
      ∀ s ∈ E, ∑' g, |ν (s⁻¹ * g) - ν g| ≤ ε

/-- **Main theorem.** A finitely generated group of finite periodic asymptotic dimension is
amenable. -/
def MainClaim : Prop :=
  ∀ (G : Type) [Group G] (ι : Type) [Finite ι] (P : Group.Generators G ι),
    pdim P < ⊤ → ReiterCondition G

/-- Standard fact, proved here: nonabelian free groups of finite rank are not amenable. -/
def FreeGroupNotAmenableClaim : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ ReiterCondition (FreeGroup (Fin n))

/-- **Corollary (Poirier–Salo, Conjecture 9.12; Salo's question Q58004875 for `n = 2`).**
For `n ≥ 2` and every finite generating family of the free group of rank `n`, the periodic
asymptotic dimension is infinite. -/
def FreeGroupClaim : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (ι : Type) [Finite ι] (P : Group.Generators (FreeGroup (Fin n)) ι),
    pdim P = ⊤

end Pdim
