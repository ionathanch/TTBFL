module

public import Mathlib.Order.RelClasses
public import Mathlib.Order.BoundedOrder.Basic

public section

/-*----------------------------------------------------------
  Typeclass for levels and their required properties:
  * Wellfoundedness is needed to build the logical relation
  * Transitivity is needed for cumulativity of the LR
  * Trichotomy is needed for determinism of the LR
  * Cofinality is needed since every type has a type
----------------------------------------------------------*-/

class LevelClasses (L : Type)
  extends Preorder L, OrderBot L, IsWellOrder L lt, NoMaxOrder L
open LevelClasses

instance {L : Type} [LevelClasses L] : WellFoundedRelation L :=
  WellFounded.toWellFoundedRelation LT.lt

class LevelClass where
  L : Type
  lc : LevelClasses L

attribute [implicit_reducible, instance] LevelClass.lc

/-*---------------------------------
  The naturals are suitable levels
---------------------------------*-/

instance instNoMaxOrderNat : NoMaxOrder Nat where
  exists_gt := λ i ↦ ⟨Nat.succ i, by omega⟩

@[implicit_reducible]
instance NatLevel : LevelClass where
  L := Nat
  lc := {
    bot := 0,
    bot_le := λ _ ↦ by simp,
    le_refl := λ _ ↦ Nat.le.refl,
    le_trans := λ _ _ _ ↦ Nat.le_trans,
    lt_iff_le_not_ge := by omega
  }

@[implicit_reducible]
instance {n} : OfNat NatLevel.L n where
  ofNat := n
