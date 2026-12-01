import OMAStatements.S_mo_180252
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation

/-! A seven-element counterexample to Question 1 of MathOverflow 180252.
https://mathoverflow.net/questions/180252 -/

open OMA.S_mo_180252

namespace UniversalComposition

private def tableLE {n : ℕ} (edges : List (Fin n × Fin n)) (a b : Fin n) : Prop :=
  a = b ∨ (a, b) ∈ edges

instance {n : ℕ} (edges : List (Fin n × Fin n)) (a b : Fin n) : Decidable (tableLE edges a b) :=
  inferInstanceAs (Decidable (a = b ∨ (a, b) ∈ edges))

private abbrev tableOrder {n : ℕ} (edges : List (Fin n × Fin n))
    (transitive : ∀ a b c, tableLE edges a b → tableLE edges b c → tableLE edges a c)
    (antisymmetric : ∀ a b, tableLE edges a b → tableLE edges b a → a = b) : PartialOrder (Fin n) where
  le := tableLE edges
  lt a b := tableLE edges a b ∧ ¬ tableLE edges b a
  le_refl a := Or.inl rfl
  le_trans := transitive
  le_antisymm := antisymmetric

private def xEdges : List (Fin 7 × Fin 7) := [(0, 6), (1, 5), (2, 4), (2, 5), (3, 4), (3, 6)]
private def yEdges : List (Fin 5 × Fin 5) := [(0, 4), (1, 3), (2, 3), (2, 4)]
private def zEdges : List (Fin 4 × Fin 4) := [(0, 3), (1, 3), (2, 3)]

private abbrev xOrder : PartialOrder (Fin 7) := tableOrder xEdges (by decide +kernel) (by decide +kernel)
private abbrev yOrder : PartialOrder (Fin 5) := tableOrder yEdges (by decide +kernel) (by decide +kernel)
private abbrev zOrder : PartialOrder (Fin 4) := tableOrder zEdges (by decide +kernel) (by decide +kernel)

private def fValues : Fin 7 → Fin 5 := ![0, 1, 2, 2, 2, 3, 4]
private def gValues : Fin 5 → Fin 4 := ![0, 1, 2, 3, 3]
private def hValues : Fin 7 → Fin 4 := ![1, 0, 0, 1, 3, 0, 1]

private def f : @OrderHom (Fin 7) (Fin 5) xOrder.toPreorder yOrder.toPreorder := by
  let : PartialOrder (Fin 7) := xOrder
  let : PartialOrder (Fin 5) := yOrder
  exact ⟨fValues, by
    change ∀ a b, tableLE xEdges a b → tableLE yEdges (fValues a) (fValues b)
    decide +kernel⟩

private def g : @OrderHom (Fin 5) (Fin 4) yOrder.toPreorder zOrder.toPreorder := by
  let : PartialOrder (Fin 5) := yOrder
  let : PartialOrder (Fin 4) := zOrder
  exact ⟨gValues, by
    change ∀ a b, tableLE yEdges a b → tableLE zEdges (gValues a) (gValues b)
    decide +kernel⟩

private def h : @OrderHom (Fin 7) (Fin 4) xOrder.toPreorder zOrder.toPreorder := by
  let : PartialOrder (Fin 7) := xOrder
  let : PartialOrder (Fin 4) := zOrder
  exact ⟨hValues, by
    change ∀ a b, tableLE xEdges a b → tableLE zEdges (hValues a) (hValues b)
    decide +kernel⟩

private theorem left_branch : ∀ a b c : Fin 5, a ≠ 1 → b ≠ 2 → c ≠ 3 →
    tableLE yEdges a c → tableLE yEdges b c → b = 0 ∨ b = 4 := by decide +kernel

private theorem right_branch : ∀ a b c : Fin 5, a ≠ 0 → b ≠ 2 → c ≠ 4 →
    tableLE yEdges a c → tableLE yEdges b c → b = 1 ∨ b = 3 := by decide +kernel

private theorem no_common_upper : ∀ a b c : Fin 5, (a = 0 ∨ a = 4) → (b = 1 ∨ b = 3) →
    tableLE yEdges a c → ¬ tableLE yEdges b c := by decide +kernel

private theorem f_universal : @Universal (Fin 7) (Fin 5) xOrder yOrder f := by
  let : PartialOrder (Fin 7) := xOrder
  let : PartialOrder (Fin 5) := yOrder
  intro k
  by_contra hn
  have diff (i : Fin 7) : k i ≠ fValues i := fun hi => hn ⟨i, hi⟩
  have leftBound : k 2 = 0 ∨ k 2 = 4 := left_branch _ _ _ (diff 1) (diff 2) (diff 5)
    (k.monotone (show tableLE xEdges 1 5 by decide +kernel))
    (k.monotone (show tableLE xEdges 2 5 by decide +kernel))
  have rightBound : k 3 = 1 ∨ k 3 = 3 := right_branch _ _ _ (diff 0) (diff 3) (diff 6)
    (k.monotone (show tableLE xEdges 0 6 by decide +kernel))
    (k.monotone (show tableLE xEdges 3 6 by decide +kernel))
  exact no_common_upper _ _ _ leftBound rightBound
    (k.monotone (show tableLE xEdges 2 4 by decide +kernel))
    (k.monotone (show tableLE xEdges 3 4 by decide +kernel))

private theorem below_non_top : ∀ a b : Fin 4, tableLE zEdges a b → b ≠ 3 → a = b := by
  decide +kernel

private theorem z_cases : ∀ a : Fin 4, a ≠ 3 → a = 0 ∨ a = 1 ∨ a = 2 := by decide +kernel

private theorem g_universal : @Universal (Fin 5) (Fin 4) yOrder zOrder g := by
  let : PartialOrder (Fin 5) := yOrder
  let : PartialOrder (Fin 4) := zOrder
  intro k
  by_contra hn
  have diff (i : Fin 5) : k i ≠ gValues i := fun hi => hn ⟨i, hi⟩
  have k03 : k 0 = k 4 := below_non_top _ _
    (k.monotone (show tableLE yEdges 0 4 by decide +kernel)) (diff 4)
  have k13 : k 1 = k 3 := below_non_top _ _
    (k.monotone (show tableLE yEdges 1 3 by decide +kernel)) (diff 3)
  have k23 : k 2 = k 3 := below_non_top _ _
    (k.monotone (show tableLE yEdges 2 3 by decide +kernel)) (diff 3)
  have k24 : k 2 = k 4 := below_non_top _ _
    (k.monotone (show tableLE yEdges 2 4 by decide +kernel)) (diff 4)
  rcases z_cases _ (diff 3) with h0 | h1 | h2
  · exact diff 0 (k03.trans (k24.symm.trans (k23.trans h0)))
  · exact diff 1 (k13.trans h1)
  · exact diff 2 (k23.trans h2)

private theorem values_avoid : ∀ i : Fin 7, hValues i ≠ gValues (fValues i) := by decide +kernel

universe u v w

private theorem universal_lift {α β : Type} [PartialOrder α] [PartialOrder β]
    {s : α →o β} (hs : Universal s) : Universal (s.uliftMap : ULift.{u} α →o ULift.{v} β) := by
  intro k
  let run : α →o β := ⟨fun a => (k (ULift.up a)).down, fun _ _ hab => k.monotone hab⟩
  obtain ⟨a, e⟩ := hs run
  exact ⟨ULift.up a, congrArg ULift.up e⟩

theorem result : type_of% @OMA.S_mo_180252.main.{u, v, w} := by
  intro claim
  let : PartialOrder (Fin 7) := xOrder
  let : PartialOrder (Fin 5) := yOrder
  let : PartialOrder (Fin 4) := zOrder
  let fl : ULift.{u} (Fin 7) →o ULift.{v} (Fin 5) := f.uliftMap
  let gl : ULift.{v} (Fin 5) →o ULift.{w} (Fin 4) := g.uliftMap
  let hl : ULift.{u} (Fin 7) →o ULift.{w} (Fin 4) := h.uliftMap
  obtain ⟨a, ha⟩ := claim _ _ _ fl gl (universal_lift f_universal) (universal_lift g_universal) hl
  have he := congrArg (fun b : ULift.{w} (Fin 4) => b.down) ha
  exact values_avoid a.down he

end UniversalComposition

universe u v w

theorem OMA.solution : type_of% @OMA.S_mo_180252.main.{u, v, w} := UniversalComposition.result
