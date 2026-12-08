import Pdim.Bump
import Pdim.FreeGroup

/-!
# Main theorem: finite periodic asymptotic dimension implies Reiter's condition

Steps 2 and 3 of the source note, unnormalised. Let `H` be the (finite-index) stabiliser of the periodic
colouring. For each `g`, the vector `μ_g(h) = w g (g h)` depends only on the coset `H g`. We sum `μ_g` over
one representative `g` of each such coset (we use `g = q.out⁻¹` for `q ∈ G ⧸ H`) and get `M`. Then:

* the total mass of `M` is at least `[G : H] · R`, from each point's own component;
* `‖s · M − M‖₁ ≤ [G : H] · 2 (d + 1) |s|`, from right multiplication permuting cosets and from
  `sum_abs_wt_sub_le`.

Normalising, `ν = M / ‖M‖₁` has `‖s · ν − ν‖₁ ≤ 2 (d + 1) |s| / R`, which is `≤ ε` for `R` large.
-/

namespace Pdim

open Classical

variable {G : Type*} [Group G] {ι : Type*}

section Average

variable (P : Group.Generators G ι) [Finite ι] {d : ℕ} (x : G → Fin (d + 1)) (R : ℕ)
  (hfin : ∀ a, (monoComponent P x (2 * R) a).Finite) (H : Subgroup G) [Fintype (G ⧸ H)]

/-- The local vector `μ_g(h) = w g (g h)`. -/
noncomputable def mu (g h : G) : ℝ := wt P x R hfin g (g * h)

/-- Representative `q.out⁻¹` of the right coset `H q.out⁻¹`. -/
noncomputable def rep (q : G ⧸ H) : G := (Quotient.out q)⁻¹

/-- The averaged (unnormalised) vector. -/
noncomputable def avg (h : G) : ℝ := ∑ q : G ⧸ H, mu P x R hfin (rep H q) h

/-- A finite set outside which `avg` vanishes. -/
noncomputable def suppAvg : Finset G :=
  Finset.univ.biUnion fun q : G ⧸ H =>
    (supp (P := P) (x := x) (R := R) (hfin := hfin) (rep H q)).image ((rep H q)⁻¹ * ·)

variable {P x R hfin H}
variable (hH : ∀ k ∈ H, ∀ y, x (k * y) = x y)
include hH

omit [Finite ι] [Fintype (G ⧸ H)] in
lemma mu_coset {a b : G} (hab : a⁻¹ * b ∈ H) : mu P x R hfin a⁻¹ = mu P x R hfin b⁻¹ := by
  funext h
  have e : a⁻¹ = (a⁻¹ * b) * b⁻¹ := by group
  unfold mu
  rw [e, mul_assoc (a⁻¹ * b), wt_translate hH hab]

omit [Finite ι] in
lemma sum_mu_rep_mul (s h : G) :
    ∑ q : G ⧸ H, mu P x R hfin (rep H q * s) h = avg P x R hfin H h := by
  unfold avg
  have hq : ∀ q : G ⧸ H, mu P x R hfin (rep H q * s) h =
      mu P x R hfin (rep H (MulAction.toPerm s⁻¹ q)) h := by
    intro q
    have e : rep H q * s = (s⁻¹ * Quotient.out q)⁻¹ := by simp [rep]
    rw [e, rep]
    refine congrFun (mu_coset hH ?_) h
    rw [← QuotientGroup.eq]
    simp only [MulAction.toPerm_apply, QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
  rw [Finset.sum_congr rfl fun q _ => hq q]
  exact Equiv.sum_comp (MulAction.toPerm s⁻¹) (fun q => mu P x R hfin (rep H q) h)

omit hH in
lemma avg_eq_zero {h : G} (hh : h ∉ suppAvg P x R hfin H) : avg P x R hfin H h = 0 := by
  unfold avg
  refine Finset.sum_eq_zero fun q _ => ?_
  unfold mu
  apply wt_eq_zero_of_not_mem
  intro hm
  apply hh
  simp only [suppAvg, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨q, _, hm, by simp⟩

omit hH [Finite ι] in
lemma avg_nonneg (h : G) : 0 ≤ avg P x R hfin H h :=
  Finset.sum_nonneg fun _ _ => wt_nonneg _ _

omit hH in
lemma mass_ge_aux (q : G ⧸ H) :
    (R : ℝ) ≤ ∑ h ∈ suppAvg P x R hfin H, mu P x R hfin (rep H q) h := by
  set g := rep H q
  have hsub : (cs P x R hfin g).image (g⁻¹ * ·) ⊆ suppAvg P x R hfin H := by
    intro h hh
    simp only [suppAvg, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hh ⊢
    obtain ⟨a, ha, rfl⟩ := hh
    exact ⟨q, a, cs_subset_supp g ha, rfl⟩
  calc (R : ℝ) = ∑ a ∈ cs P x R hfin g, wt P x R hfin g a := (sum_wt_cs g).symm
    _ = ∑ h ∈ (cs P x R hfin g).image (g⁻¹ * ·), mu P x R hfin g h := by
        rw [Finset.sum_image (fun a _ b _ hab => mul_left_cancel hab)]
        simp [mu]
    _ ≤ ∑ h ∈ suppAvg P x R hfin H, mu P x R hfin g h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => wt_nonneg _ _

omit hH in
lemma mass_ge : (Fintype.card (G ⧸ H) : ℝ) * R ≤ ∑ h ∈ suppAvg P x R hfin H, avg P x R hfin H h := by
  unfold avg
  rw [Finset.sum_comm]
  have hq : ∀ q : G ⧸ H, (R : ℝ) ≤ ∑ h ∈ suppAvg P x R hfin H, mu P x R hfin (rep H q) h := by
    intro q
    exact mass_ge_aux q
  calc (Fintype.card (G ⧸ H) : ℝ) * R = ∑ _q : G ⧸ H, (R : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ ≤ _ := Finset.sum_le_sum fun q _ => hq q

omit [Finite ι] in
lemma variation_le (s : G) (V : Finset G) :
    ∑ h ∈ V, |avg P x R hfin H (s⁻¹ * h) - avg P x R hfin H h| ≤
      Fintype.card (G ⧸ H) * (2 * (d + 1) * (P.wordLength s : ℝ)) := by
  have hrw : ∀ h, avg P x R hfin H (s⁻¹ * h) - avg P x R hfin H h =
      ∑ q : G ⧸ H, (mu P x R hfin (rep H q) (s⁻¹ * h) - mu P x R hfin (rep H q * s⁻¹) h) := by
    intro h
    rw [Finset.sum_sub_distrib, sum_mu_rep_mul hH s⁻¹ h]
    rfl
  calc ∑ h ∈ V, |avg P x R hfin H (s⁻¹ * h) - avg P x R hfin H h|
      ≤ ∑ h ∈ V, ∑ q : G ⧸ H,
          |mu P x R hfin (rep H q) (s⁻¹ * h) - mu P x R hfin (rep H q * s⁻¹) h| := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [hrw]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q : G ⧸ H, ∑ h ∈ V,
          |mu P x R hfin (rep H q) (s⁻¹ * h) - mu P x R hfin (rep H q * s⁻¹) h| := Finset.sum_comm
    _ ≤ ∑ _q : G ⧸ H, 2 * (d + 1) * (P.wordLength s : ℝ) := by
        refine Finset.sum_le_sum fun q _ => ?_
        set g := rep H q
        have e : ∀ h, |mu P x R hfin g (s⁻¹ * h) - mu P x R hfin (g * s⁻¹) h| =
            |wt P x R hfin g (g * s⁻¹ * h) - wt P x R hfin (g * s⁻¹) (g * s⁻¹ * h)| := by
          intro h; simp [mu, mul_assoc]
        simp only [e]
        rw [← Finset.sum_image (f := fun a => |wt P x R hfin g a - wt P x R hfin (g * s⁻¹) a|)
          (fun a _ b _ hab => mul_left_cancel hab)]
        have := sum_abs_wt_sub_le (P := P) (x := x) (R := R) (hfin := hfin) g s⁻¹
          (V.image ((g * s⁻¹) * ·))
        rwa [P.wordLength_inv] at this
    _ = _ := by simp

end Average

/-- **Main theorem**, for a fixed generating family. -/
theorem reiter_of_pdimLE (P : Group.Generators G ι) [Finite ι] (d : ℕ) (hP : PdimLE P d) :
    ReiterCondition G := by
  intro E ε hε
  set K : ℕ := E.sup P.wordLength
  set R : ℕ := ⌈2 * (d + 1) * (K : ℝ) / ε⌉₊ + 1 with hRdef
  obtain ⟨m, x, hper, hcard⟩ := hP (2 * R)
  have hfin : ∀ a, (monoComponent P x (2 * R) a).Finite :=
    fun a => Set.finite_of_encard_le_coe (hcard a)
  obtain ⟨H, hHfin, hH⟩ := periodic_stabilizer x hper
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  set M := avg P x R hfin H
  set S := suppAvg P x R hfin H
  set Z := ∑ h ∈ S, M h
  have hk : (0 : ℝ) < Fintype.card (G ⧸ H) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨(QuotientGroup.mk 1 : G ⧸ H)⟩
  have hR : (0 : ℝ) < R := by positivity
  have hZ : (Fintype.card (G ⧸ H) : ℝ) * R ≤ Z := mass_ge
  have hZpos : 0 < Z := lt_of_lt_of_le (mul_pos hk hR) hZ
  refine ⟨fun h => M h / Z, fun h => div_nonneg (avg_nonneg h) hZpos.le, ?_, ?_, ?_⟩
  · refine (S.finite_toSet).subset fun h hh => ?_
    by_contra hS
    exact hh (by simp [avg_eq_zero (H := H) hS, M])
  · rw [tsum_eq_sum (s := S) (fun h hh => by simp [avg_eq_zero (H := H) hh, M]),
      ← Finset.sum_div, div_self hZpos.ne']
  · intro s hs
    set V := S ∪ S.image (s * ·)
    rw [tsum_eq_sum (s := V) (fun h hh => ?_)]
    swap
    · simp only [V, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hh
      have h1 : s⁻¹ * h ∉ S := fun h1 => hh.2 _ h1 (by simp)
      simp [avg_eq_zero (H := H) hh.1, avg_eq_zero (H := H) h1, M]
    have hsum : ∑ h ∈ V, |M (s⁻¹ * h) / Z - M h / Z| =
        (∑ h ∈ V, |M (s⁻¹ * h) - M h|) / Z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← sub_div, abs_div, abs_of_pos hZpos]
    rw [hsum, div_le_iff₀ hZpos]
    have hvar := variation_le (P := P) (x := x) (R := R) (hfin := hfin) (H := H) hH s V
    have hLs : (P.wordLength s : ℝ) ≤ K := by exact_mod_cast Finset.le_sup (f := P.wordLength) hs
    have hRK : 2 * (d + 1) * (K : ℝ) ≤ ε * R := by
      have h1 := Nat.le_ceil (2 * (d + 1) * (K : ℝ) / ε)
      have h2 : (2 * (d + 1) * (K : ℝ) / ε) ≤ R := by
        rw [hRdef]; push_cast; linarith
      rw [div_le_iff₀ hε] at h2
      linarith
    have hd : (0 : ℝ) ≤ 2 * (d + 1) := by positivity
    calc ∑ h ∈ V, |M (s⁻¹ * h) - M h|
        ≤ Fintype.card (G ⧸ H) * (2 * (d + 1) * (P.wordLength s : ℝ)) := hvar
      _ ≤ Fintype.card (G ⧸ H) * (ε * R) := by
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hLs hd).trans hRK) hk.le
      _ = ε * (Fintype.card (G ⧸ H) * R) := by ring
      _ ≤ ε * Z := by gcongr

lemma exists_pdimLE_of_lt_top (P : Group.Generators G ι) (h : pdim P < ⊤) : ∃ d, PdimLE P d := by
  unfold pdim at h
  obtain ⟨d, hd⟩ := iInf_lt_iff.1 h
  obtain ⟨hP, _⟩ := iInf_lt_iff.1 hd
  exact ⟨d, hP⟩

theorem mainClaim : MainClaim := by
  intro G _ ι _ P h
  obtain ⟨d, hd⟩ := exists_pdimLE_of_lt_top P h
  exact reiter_of_pdimLE P d hd

theorem freeGroupClaim : FreeGroupClaim := by
  intro n hn ι _ P
  by_contra hne
  exact freeGroup_not_reiter hn (mainClaim (FreeGroup (Fin n)) ι P (lt_top_iff_ne_top.2 hne))

end Pdim
