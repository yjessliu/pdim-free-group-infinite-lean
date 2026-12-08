import Pdim.Statement

/-!
# Free groups of rank at least two fail Reiter's condition

The proof is the paradoxical decomposition by the first letter of the reduced word. Write `W ℓ` for the
set of elements whose reduced word starts with the letter `ℓ`. For a generator `a` with letters
`a⁺ = (a, true)` and `a⁻ = (a, false)`, every element lies in `W a⁺` or in `a · W a⁻`. So an
`ε`-invariant probability vector `ν` has `ν(W a⁺) + ν(W a⁻) ≥ 1 − ε`. Doing the same for a second
generator `b` and using that the four sets are disjoint gives `2 − 2ε ≤ 1`.
-/

namespace Pdim

open FreeGroup

/-- A finitely supported real function is summable. -/
lemma summable_of_support_finite {β : Type*} {f : β → ℝ} (h : (Function.support f).Finite) :
    Summable f :=
  summable_of_ne_finset_zero (s := h.toFinset) (fun b hb => by
    simpa [Set.Finite.mem_toFinset] using hb)

variable {n : ℕ}

/-- Indicator of "the reduced word of `x` starts with the letter `ℓ`". -/
noncomputable def headInd (ℓ : Fin n × Bool) (x : FreeGroup (Fin n)) : ℝ :=
  if x.toWord.head? = some ℓ then 1 else 0

lemma headInd_nonneg (ℓ : Fin n × Bool) (x : FreeGroup (Fin n)) : 0 ≤ headInd ℓ x := by
  unfold headInd; split_ifs <;> norm_num

/-- Every element starts with `a⁺`, or becomes an element starting with `a⁻` after left
multiplication by `a⁻¹`. -/
lemma headInd_cover (i : Fin n) (x : FreeGroup (Fin n)) :
    1 ≤ headInd (i, true) x + headInd (i, false) ((of i)⁻¹ * x) := by
  unfold headInd
  have hof : (of i)⁻¹ = mk [(i, false)] := by simp [of, FreeGroup.inv_mk, FreeGroup.invRev]
  rw [hof, toWord_mk_mul_eq]
  by_cases h : x.toWord.head? = some (i, true)
  · simp only [h, ite_true]; split_ifs <;> norm_num
  · simp [h]

lemma headInd_disjoint (i j : Fin n) (hij : i ≠ j) (x : FreeGroup (Fin n)) :
    headInd (i, true) x + headInd (i, false) x + headInd (j, true) x + headInd (j, false) x ≤ 1 := by
  unfold headInd
  rcases hx : x.toWord.head? with _ | ⟨k, β⟩
  · simp
  · by_cases hk : k = i
    · subst hk
      cases β <;> simp [hij]
    · by_cases hkj : k = j
      · subst hkj; cases β <;> simp [hk]
      · simp [hk, hkj]

theorem freeGroup_not_reiter (hn : 2 ≤ n) : ¬ ReiterCondition (FreeGroup (Fin n)) := by
  intro hR
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  obtain ⟨ν, hnn, hfin, hsum1, hinv⟩ :=
    hR {(of i)⁻¹, (of j)⁻¹} (1 / 4) (by norm_num)
  -- summability of everything with support inside a translate of `supp ν`
  have hS : ∀ (c : FreeGroup (Fin n)) (f : FreeGroup (Fin n) → ℝ),
      (∀ y, ν (c * y) = 0 → f y = 0) → Summable f := by
    intro c f hf
    apply summable_of_support_finite
    refine (hfin.preimage (mul_right_injective c).injOn).subset ?_
    intro y hy
    simp only [Function.mem_support, Set.mem_preimage] at hy ⊢
    exact fun h => hy (hf y h)
  have hS1 : ∀ f : FreeGroup (Fin n) → ℝ, (∀ y, ν y = 0 → f y = 0) → Summable f :=
    fun f hf => hS 1 f (by simpa using hf)
  -- one generator: ν(W a⁺) + ν(W a⁻) ≥ 1 − ε
  have hone : ∀ k : Fin n, (of k)⁻¹ ∈ ({(of i)⁻¹, (of j)⁻¹} : Finset (FreeGroup (Fin n))) →
      1 ≤ ∑' x, ν x * headInd (k, true) x + ∑' x, ν x * headInd (k, false) x + 1 / 4 := by
    intro k hk
    have hdev := hinv _ hk
    simp only [inv_inv] at hdev
    set F : FreeGroup (Fin n) → ℝ := fun y => ν (of k * y) * headInd (k, false) y with hF
    have hFs : Summable F := hS (of k) F (fun y h => by simp [hF, h])
    have hA : Summable fun x => ν x * headInd (k, true) x :=
      hS1 _ (fun y h => by simp [h])
    have hB : Summable fun x => ν x * headInd (k, false) x :=
      hS1 _ (fun y h => by simp [h])
    have hD : Summable fun x => |ν (of k * x) - ν x| :=
      summable_of_support_finite (by
        refine ((hfin.preimage (mul_right_injective (of k)).injOn).union hfin).subset ?_
        intro y hy
        simp only [Function.mem_support, Set.mem_union, Set.mem_preimage] at hy ⊢
        by_contra hc
        push Not at hc
        exact hy (by rw [hc.1, hc.2]; simp))
    have hFe : Summable fun x => F ((of k)⁻¹ * x) :=
      (Equiv.summable_iff (Equiv.mulLeft (of k)⁻¹)).2 hFs
    -- step 1: cover
    have h1 : ∑' x, ν x ≤ ∑' x, (ν x * headInd (k, true) x + F ((of k)⁻¹ * x)) := by
      refine Summable.tsum_le_tsum (fun x => ?_) (hS1 _ (fun y h => h)) (hA.add hFe)
      have := headInd_cover k x
      have hx := hnn x
      simp only [hF, mul_inv_cancel_left]
      nlinarith
    rw [Summable.tsum_add hA hFe] at h1
    have h2 : ∑' x, F ((of k)⁻¹ * x) = ∑' y, F y :=
      Equiv.tsum_eq (Equiv.mulLeft (of k)⁻¹) F
    -- step 2: compare F with ν · ind
    have h3 : ∑' y, F y ≤ ∑' y, (ν y * headInd (k, false) y + |ν (of k * y) - ν y|) := by
      refine Summable.tsum_le_tsum (fun y => ?_) hFs (hB.add hD)
      have hi := headInd_nonneg (k, false) y
      have hi1 : headInd (k, false) y ≤ 1 := by unfold headInd; split_ifs <;> norm_num
      have hab := le_abs_self (ν (of k * y) - ν y)
      have hy0 := hnn (of k * y)
      have hm := mul_le_mul_of_nonneg_right hab hi
      have hm2 : |ν (of k * y) - ν y| * headInd (k, false) y ≤ |ν (of k * y) - ν y| := by
        have := abs_nonneg (ν (of k * y) - ν y)
        nlinarith
      simp only [hF]
      nlinarith [hnn y]
    rw [Summable.tsum_add hB hD] at h3
    linarith
  have hi := hone i (by simp)
  have hj := hone j (by simp)
  -- the four sets are disjoint
  have hdis : ∑' x, ν x * headInd (i, true) x + ∑' x, ν x * headInd (i, false) x +
      ∑' x, ν x * headInd (j, true) x + ∑' x, ν x * headInd (j, false) x ≤ 1 := by
    have s1 : ∀ ℓ, Summable fun x => ν x * headInd ℓ x := fun ℓ => hS1 _ (fun y h => by simp [h])
    rw [← Summable.tsum_add (s1 _) (s1 _), ← Summable.tsum_add ((s1 _).add (s1 _)) (s1 _),
      ← Summable.tsum_add (((s1 _).add (s1 _)).add (s1 _)) (s1 _), ← hsum1]
    refine Summable.tsum_le_tsum (fun x => ?_)
      ((((s1 _).add (s1 _)).add (s1 _)).add (s1 _)) (hS1 _ (fun y h => h))
    have := headInd_disjoint i j hij x
    have hx := hnn x
    nlinarith
  linarith

theorem freeGroupNotAmenableClaim : FreeGroupNotAmenableClaim :=
  fun _ hn => freeGroup_not_reiter hn

end Pdim
