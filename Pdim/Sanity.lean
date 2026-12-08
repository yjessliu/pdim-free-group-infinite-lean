import Pdim.Main

/-!
# Sanity checks (non-vacuity)

* Every finite group has `pdim ≤ 0`, so `PdimLE` can hold, and the free-group claim is not true by
  accident of an unsatisfiable definition.
* The free group of rank two has a finite generating family, so the free-group claim is not vacuous.
-/

namespace Pdim

theorem pdimLE_zero_of_finite {G : Type*} [Group G] [Finite G] {ι : Type*}
    (P : Group.Generators G ι) : PdimLE P 0 := by
  intro r
  refine ⟨Nat.card G, fun _ => 0, Set.toFinite _, fun a => ?_⟩
  calc (monoComponent P (fun _ => (0 : Fin 1)) r a).encard ≤ (Set.univ : Set G).encard :=
        Set.encard_le_encard (Set.subset_univ _)
    _ = Nat.card G := by rw [Set.encard_univ, ENat.card_eq_coe_natCard]

theorem pdim_eq_zero_of_finite {G : Type*} [Group G] [Finite G] {ι : Type*}
    (P : Group.Generators G ι) : pdim P = 0 :=
  le_antisymm (iInf₂_le 0 (pdimLE_zero_of_finite P)) (zero_le)

/-- The standard generators `a, b` of the free group of rank two. -/
def freeGroupGenerators : Group.Generators (FreeGroup (Fin 2)) (Fin 2) :=
  ⟨FreeGroup.of, FreeGroup.closure_range_of _⟩

example : pdim freeGroupGenerators = ⊤ := freeGroupClaim 2 le_rfl (Fin 2) freeGroupGenerators

end Pdim
