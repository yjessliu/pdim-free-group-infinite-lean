import Pdim.Statement

/-!
# Basic facts: balls, periodic colourings, monochromatic components
-/

namespace Pdim

variable {G : Type*} [Group G] {ι : Type*}

/-- Word-metric balls are finite when the generating family is finite. -/
lemma ball_finite (P : Group.Generators G ι) [Finite ι] (R : ℕ) :
    {g : G | P.wordLength g ≤ R}.Finite := by
  refine ((List.finite_length_le (ι × Bool) R).image P.wordProd).subset ?_
  intro g hg
  obtain ⟨l, hl, rfl⟩ := (P.wordLength_le_iff g).1 hg
  exact ⟨l, hl, rfl⟩

/-- A periodic colouring is invariant under a subgroup of finite index (its stabiliser). -/
lemma periodic_stabilizer {n : ℕ} (x : G → Fin n) (hx : IsPeriodic x) :
    ∃ H : Subgroup G, Finite (G ⧸ H) ∧ ∀ k ∈ H, ∀ y, x (k * y) = x y := by
  let _ : MulAction G (G → Fin n) := arrowAction
  refine ⟨MulAction.stabilizer G x, ?_, ?_⟩
  · have horb : (MulAction.orbit G x).Finite := hx
    have := horb.to_subtype
    exact Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G x)
  · intro k hk y
    have hk' : k⁻¹ ∈ MulAction.stabilizer G x := inv_mem hk
    have := congrFun (MulAction.mem_stabilizer_iff.1 hk') y
    change x ((k⁻¹)⁻¹ * y) = x y at this
    simpa using this

section Components

variable (P : Group.Generators G ι) {n : ℕ} (x : G → Fin n) (r : ℕ)

lemma monoAdj_symm {a b : G} (h : MonoAdj P x r a b) : MonoAdj P x r b a := by
  refine ⟨h.1.symm, ?_⟩
  have h2 := h.2
  unfold wordDist at h2 ⊢
  rw [← P.wordLength_inv (a⁻¹ * b)] at h2
  simpa using h2

lemma mem_self (a : G) : a ∈ monoComponent P x r a := Relation.ReflTransGen.refl

lemma mem_symm {a b : G} (h : b ∈ monoComponent P x r a) : a ∈ monoComponent P x r b := by
  have : Std.Symm (MonoAdj P x r) := ⟨fun _ _ h => monoAdj_symm P x r h⟩
  exact (Relation.ReflTransGen.stdSymm (r := MonoAdj P x r)).symm _ _ h

lemma mem_trans {a b c : G} (h1 : b ∈ monoComponent P x r a) (h2 : c ∈ monoComponent P x r b) :
    c ∈ monoComponent P x r a :=
  Relation.ReflTransGen.trans h1 h2

lemma comp_eq {a b : G} (h : b ∈ monoComponent P x r a) :
    monoComponent P x r b = monoComponent P x r a := by
  ext c
  exact ⟨fun hc => mem_trans P x r h hc, fun hc => mem_trans P x r (mem_symm P x r h) hc⟩

lemma colour_eq {a b : G} (h : b ∈ monoComponent P x r a) : x b = x a := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact hbc.1.symm.trans ih

lemma adj_mem {a b : G} (hc : x a = x b) (hd : P.wordLength (a⁻¹ * b) ≤ r) :
    b ∈ monoComponent P x r a :=
  Relation.ReflTransGen.single ⟨hc, hd⟩

/-- Left translation by an element of the stabiliser maps components to components. -/
lemma mem_translate {H : Subgroup G} (hH : ∀ k ∈ H, ∀ y, x (k * y) = x y) {k : G} (hk : k ∈ H)
    {a b : G} (h : b ∈ monoComponent P x r a) : k * b ∈ monoComponent P x r (k * a) := by
  show Relation.ReflTransGen (MonoAdj P x r) (k * a) (k * b)
  refine Relation.ReflTransGen.lift (r := MonoAdj P x r) (fun y => k * y) (fun u v huv => ?_)
    a b (show Relation.ReflTransGen (MonoAdj P x r) a b from h)
  refine ⟨by simp only [hH k hk]; exact huv.1, ?_⟩
  have := huv.2
  unfold wordDist at this ⊢
  simpa [mul_assoc] using this

end Components

end Pdim
