import Pdim.Basic

/-!
# The bump functions (Step 1 of the proof, unnormalised)

Fix a colouring `x` with `d + 1` colours whose monochromatic `2R`-components are finite. For a point
`g` and a component `P`, the bump is `f_P(g) = max(0, R − d(g, P))`, computed in `ℕ` as
`max_{p ∈ P} (R − |g⁻¹ p|)` with truncated subtraction. We index by points: `f g a` is the bump of the
component of `a`, and `w g a = f g a / |C(a)|`. Summed over the points `a` of one component, `w g a`
gives back `f_P(g)`.

Main estimate (`sum_abs_w_sub_le`): for any finite set `U`,
`∑_{a ∈ U} |w g a − w (g s) a| ≤ 2 (d + 1) |s|`.
-/

namespace Pdim

open Classical

variable {G : Type*} [Group G] {ι : Type*}

section Bump

variable (P : Group.Generators G ι) {d : ℕ} (x : G → Fin (d + 1)) (R : ℕ)
  (hfin : ∀ a, (monoComponent P x (2 * R) a).Finite)

/-- The component of `a`, as a finset. -/
noncomputable def cs (a : G) : Finset G := (hfin a).toFinset

/-- The bump of the component of `a`, seen from `g`. -/
noncomputable def bump (g a : G) : ℕ := (cs P x R hfin a).sup fun p => R - P.wordLength (g⁻¹ * p)

/-- The bump divided by the size of the component. -/
noncomputable def wt (g a : G) : ℝ := (bump P x R hfin g a : ℝ) / (cs P x R hfin a).card

variable {P x R hfin}

lemma mem_cs {a b : G} : b ∈ cs P x R hfin a ↔ b ∈ monoComponent P x (2 * R) a := by
  simp [cs]

lemma self_mem_cs (a : G) : a ∈ cs P x R hfin a := mem_cs.2 (mem_self P x _ a)

lemma cs_eq {a b : G} (h : b ∈ monoComponent P x (2 * R) a) : cs P x R hfin b = cs P x R hfin a := by
  ext c; simp only [mem_cs, comp_eq P x _ h]

lemma cs_card_pos (a : G) : 0 < (cs P x R hfin a).card :=
  Finset.card_pos.2 ⟨a, self_mem_cs a⟩

lemma bump_le (g a : G) : bump P x R hfin g a ≤ R :=
  Finset.sup_le fun _ _ => Nat.sub_le _ _

lemma bump_self (g : G) : bump P x R hfin g g = R := by
  refine le_antisymm (bump_le g g) ?_
  have := Finset.le_sup (f := fun p => R - P.wordLength (g⁻¹ * p)) (self_mem_cs (hfin := hfin) g)
  simp only [inv_mul_cancel, P.wordLength_one, Nat.sub_zero] at this
  exact this

lemma bump_congr (g : G) {a b : G} (h : b ∈ monoComponent P x (2 * R) a) :
    bump P x R hfin g b = bump P x R hfin g a := by
  unfold bump; rw [cs_eq h]

lemma bump_mul_le (g s a : G) :
    bump P x R hfin (g * s) a ≤ bump P x R hfin g a + P.wordLength s := by
  unfold bump
  refine Finset.sup_le fun p hp => ?_
  have h1 : R - P.wordLength (g⁻¹ * p) ≤ _ :=
    Finset.le_sup (f := fun p => R - P.wordLength (g⁻¹ * p)) hp
  have h2 : P.wordLength (g⁻¹ * p) ≤ P.wordLength s + P.wordLength ((g * s)⁻¹ * p) := by
    have := P.wordLength_mul_le s ((g * s)⁻¹ * p)
    simpa [mul_assoc] using this
  show R - P.wordLength ((g * s)⁻¹ * p) ≤ _
  omega

lemma le_bump_mul (g s a : G) :
    bump P x R hfin g a ≤ bump P x R hfin (g * s) a + P.wordLength s := by
  unfold bump
  refine Finset.sup_le fun p hp => ?_
  have h1 : R - P.wordLength ((g * s)⁻¹ * p) ≤ _ :=
    Finset.le_sup (f := fun p => R - P.wordLength ((g * s)⁻¹ * p)) hp
  have h2 : P.wordLength ((g * s)⁻¹ * p) ≤ P.wordLength s + P.wordLength (g⁻¹ * p) := by
    have := P.wordLength_mul_le s⁻¹ (g⁻¹ * p)
    simpa [mul_assoc, P.wordLength_inv] using this
  show R - P.wordLength (g⁻¹ * p) ≤ _
  omega

lemma bump_pos {g a : G} (h : 0 < bump P x R hfin g a) :
    ∃ p ∈ monoComponent P x (2 * R) a, P.wordLength (g⁻¹ * p) < R := by
  obtain ⟨p, hp, hlt⟩ := Finset.lt_sup_iff.1 h
  exact ⟨p, mem_cs.1 hp, by omega⟩

/-- Two same-coloured components that are both seen from `g` coincide. -/
lemma bump_unique {g a b : G} (hc : x a = x b) (ha : 0 < bump P x R hfin g a)
    (hb : 0 < bump P x R hfin g b) : b ∈ monoComponent P x (2 * R) a := by
  obtain ⟨p, hp, hpR⟩ := bump_pos ha
  obtain ⟨q, hq, hqR⟩ := bump_pos hb
  have hpq : P.wordLength (p⁻¹ * q) ≤ 2 * R := by
    have := P.wordLength_mul_le (p⁻¹ * g) (g⁻¹ * q)
    have e : P.wordLength (p⁻¹ * g) = P.wordLength (g⁻¹ * p) := by
      rw [← P.wordLength_inv]; simp
    simp only [mul_assoc, mul_inv_cancel_left] at this
    omega
  have hcol : x p = x q := by
    rw [colour_eq P x _ hp, colour_eq P x _ hq, hc]
  have hqp : q ∈ monoComponent P x (2 * R) p := adj_mem P x _ hcol hpq
  exact mem_trans P x _ (mem_trans P x _ hp hqp) (mem_symm P x _ hq)

lemma wt_nonneg (g a : G) : 0 ≤ wt P x R hfin g a := by
  unfold wt; positivity

/-- Translation invariance under the stabiliser. -/
lemma cs_translate {H : Subgroup G} (hH : ∀ k ∈ H, ∀ y, x (k * y) = x y) {k : G} (hk : k ∈ H)
    (a : G) : cs P x R hfin (k * a) = (cs P x R hfin a).image (k * ·) := by
  ext b
  simp only [mem_cs, Finset.mem_image]
  constructor
  · intro hb
    refine ⟨k⁻¹ * b, ?_, by simp⟩
    have := mem_translate P x _ hH (inv_mem hk) hb
    simpa using this
  · rintro ⟨c, hc, rfl⟩
    exact mem_translate P x _ hH hk hc

lemma wt_translate {H : Subgroup G} (hH : ∀ k ∈ H, ∀ y, x (k * y) = x y) {k : G} (hk : k ∈ H)
    (g a : G) : wt P x R hfin (k * g) (k * a) = wt P x R hfin g a := by
  unfold wt bump
  rw [cs_translate hH hk, Finset.sup_image, Finset.card_image_of_injective _ (mul_right_injective k)]
  congr 3
  funext p
  simp [mul_assoc]

/-- Within one colour, the points whose component is seen from `g` carry total weight `≤ 1`. -/
lemma sum_inv_card_le_one (g : G) (c : Fin (d + 1)) (V : Finset G)
    (hV : ∀ a ∈ V, x a = c ∧ 0 < bump P x R hfin g a) :
    ∑ a ∈ V, (1 : ℝ) / (cs P x R hfin a).card ≤ 1 := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
  · simp
  have hsub : ∀ a ∈ V, a ∈ monoComponent P x (2 * R) a0 := fun a ha =>
    bump_unique ((hV a0 ha0).1.trans (hV a ha).1.symm) (hV a0 ha0).2 (hV a ha).2
  have heq : ∀ a ∈ V, (1 : ℝ) / (cs P x R hfin a).card = 1 / (cs P x R hfin a0).card :=
    fun a ha => by rw [cs_eq (hsub a ha)]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  have hcard : V.card ≤ (cs P x R hfin a0).card :=
    Finset.card_le_card fun a ha => mem_cs.2 (hsub a ha)
  have hpos : (0 : ℝ) < (cs P x R hfin a0).card := by exact_mod_cast cs_card_pos a0
  rw [mul_one_div, div_le_one hpos]
  exact_mod_cast hcard

/-- Summed over any finite set, the points seen from `g` carry total weight `≤ d + 1`. -/
lemma sum_seen_le (g : G) (U : Finset G) :
    ∑ a ∈ U, (if 0 < bump P x R hfin g a then (1 : ℝ) / (cs P x R hfin a).card else 0) ≤ d + 1 := by
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise (U.filter fun a => 0 < bump P x R hfin g a) x]
  calc ∑ c : Fin (d + 1), ∑ a ∈ U.filter (fun a => 0 < bump P x R hfin g a) with x a = c,
        (1 : ℝ) / (cs P x R hfin a).card
      ≤ ∑ _c : Fin (d + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun c _ => sum_inv_card_le_one g c _ fun a ha => ?_
        simp only [Finset.mem_filter] at ha
        exact ⟨ha.2, ha.1.2⟩
    _ = d + 1 := by simp

/-- **Main estimate.** `∑_{a ∈ U} |w g a − w (g s) a| ≤ 2 (d + 1) |s|`. -/
lemma sum_abs_wt_sub_le (g s : G) (U : Finset G) :
    ∑ a ∈ U, |wt P x R hfin g a - wt P x R hfin (g * s) a| ≤
      2 * (d + 1) * (P.wordLength s : ℝ) := by
  set L : ℝ := (P.wordLength s : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hpt : ∀ a ∈ U, |wt P x R hfin g a - wt P x R hfin (g * s) a| ≤
      L * ((if 0 < bump P x R hfin g a then (1 : ℝ) / (cs P x R hfin a).card else 0) +
        (if 0 < bump P x R hfin (g * s) a then (1 : ℝ) / (cs P x R hfin a).card else 0)) := by
    intro a _
    have hc : (0 : ℝ) < (cs P x R hfin a).card := by exact_mod_cast cs_card_pos a
    have h1 := bump_mul_le (P := P) (x := x) (R := R) (hfin := hfin) g s a
    have h2 := le_bump_mul (P := P) (x := x) (R := R) (hfin := hfin) g s a
    unfold wt
    rw [← sub_div, abs_div, abs_of_pos hc]
    have habs : |(bump P x R hfin g a : ℝ) - bump P x R hfin (g * s) a| ≤ L := by
      rw [abs_le]; constructor <;> [skip; skip] <;>
        · have := (Nat.cast_le (α := ℝ)).2 h1; have := (Nat.cast_le (α := ℝ)).2 h2
          push_cast at *; linarith
    by_cases ha : 0 < bump P x R hfin g a
    · have : (1 : ℝ) / (cs P x R hfin a).card ≤
          (if 0 < bump P x R hfin g a then (1 : ℝ) / (cs P x R hfin a).card else 0) +
          (if 0 < bump P x R hfin (g * s) a then (1 : ℝ) / (cs P x R hfin a).card else 0) := by
        simp only [ha, ↓reduceIte]; split_ifs <;> [linarith [one_div_pos.2 hc]; linarith]
      calc |(bump P x R hfin g a : ℝ) - bump P x R hfin (g * s) a| / (cs P x R hfin a).card
          ≤ L / (cs P x R hfin a).card := div_le_div_of_nonneg_right habs hc.le
        _ = L * (1 / (cs P x R hfin a).card) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hL
    · by_cases hb : 0 < bump P x R hfin (g * s) a
      · simp only [ha, hb, ↓reduceIte, zero_add]
        calc |(bump P x R hfin g a : ℝ) - bump P x R hfin (g * s) a| / (cs P x R hfin a).card
            ≤ L / (cs P x R hfin a).card := div_le_div_of_nonneg_right habs hc.le
          _ = L * (1 / (cs P x R hfin a).card) := by ring
      · have e1 : bump P x R hfin g a = 0 := by omega
        have e2 : bump P x R hfin (g * s) a = 0 := by omega
        simp [e1, e2]
  calc ∑ a ∈ U, |wt P x R hfin g a - wt P x R hfin (g * s) a|
      ≤ ∑ a ∈ U, L * ((if 0 < bump P x R hfin g a then (1 : ℝ) / (cs P x R hfin a).card else 0) +
        (if 0 < bump P x R hfin (g * s) a then (1 : ℝ) / (cs P x R hfin a).card else 0)) :=
        Finset.sum_le_sum hpt
    _ = L * (∑ a ∈ U, (if 0 < bump P x R hfin g a then (1 : ℝ) / (cs P x R hfin a).card else 0) +
        ∑ a ∈ U, (if 0 < bump P x R hfin (g * s) a then (1 : ℝ) / (cs P x R hfin a).card else 0)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ L * ((d + 1) + (d + 1)) := by
        gcongr
        · exact sum_seen_le g U
        · exact sum_seen_le (g * s) U
    _ = 2 * (d + 1) * L := by ring

/-- The finite set of points `a` with `w g a ≠ 0` (a superset). -/
noncomputable def supp [Finite ι] (g : G) : Finset G :=
  (ball_finite P R).toFinset.biUnion fun b => cs P x R hfin (g * b)

lemma wt_eq_zero_of_not_mem [Finite ι] {g a : G} (ha : a ∉ supp (P := P) (x := x) (R := R) (hfin := hfin) g) :
    wt P x R hfin g a = 0 := by
  by_contra hne
  apply ha
  have hpos : 0 < bump P x R hfin g a := by
    by_contra h0
    apply hne
    unfold wt
    simp [Nat.eq_zero_of_not_pos h0]
  obtain ⟨p, hp, hpR⟩ := bump_pos hpos
  simp only [supp, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨g⁻¹ * p, hpR.le, ?_⟩
  rw [mem_cs, mul_inv_cancel_left]
  exact mem_symm P x _ hp

lemma cs_subset_supp [Finite ι] (g : G) :
    cs P x R hfin g ⊆ supp (P := P) (x := x) (R := R) (hfin := hfin) g := by
  intro a ha
  simp only [supp, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨1, by simp [P.wordLength_one], by simpa using ha⟩

/-- The total weight seen from `g` on its own component is `R`. -/
lemma sum_wt_cs (g : G) : ∑ a ∈ cs P x R hfin g, wt P x R hfin g a = R := by
  have hc : (0 : ℝ) < (cs P x R hfin g).card := by exact_mod_cast cs_card_pos g
  have heq : ∀ a ∈ cs P x R hfin g, wt P x R hfin g a = (R : ℝ) / (cs P x R hfin g).card := by
    intro a ha
    have hm := mem_cs.1 ha
    unfold wt
    rw [bump_congr g hm, cs_eq hm, bump_self]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  field_simp

end Bump

end Pdim
