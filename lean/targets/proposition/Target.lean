import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic

/-- The bounded, finite-valued T₀ quasi-metric axioms from Section 2. -/
def AgyingiGabaGeneralN5.BoundedT0 {X : Type} (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧
  (∀ x, d x x = 0) ∧
  (∀ x y z, d x z ≤ d x y + d y z) ∧
  (∀ x y, d x y = 0 → d y x = 0 → x = y) ∧
  (∃ M : ℝ, ∀ x y, d x y ≤ M)

/-- Section 2, equation (1). A set of triples records the range of the family
of centers, forward radii and backward radii, including an empty family. -/
def AgyingiGabaGeneralN5.QHyperconvex {X : Type} (d : X → X → ℝ) : Prop :=
  ∀ S : Set (X × ℝ × ℝ),
    (∀ p ∈ S, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) →
    (∀ p ∈ S, ∀ q ∈ S, d p.1 q.1 ≤ p.2.1 + q.2.2) →
    ∃ z : X, ∀ p ∈ S, d p.1 z ≤ p.2.1 ∧ d z p.1 ≤ p.2.2

/-- A pentagon with chain indices 0 < 1 < 2 < 4 and the other branch at 3.
The bounds for each cross pair are taken in the entire ambient order. -/
def AgyingiGabaGeneralN5.ContainsPentagon {X : Type} (d : X → X → ℝ) : Prop :=
  letI : LE X := ⟨fun x y => d x y = 0⟩
  ∃ e : Fin 5 ↪ X,
    e 0 ≤ e 1 ∧ e 1 ≤ e 2 ∧ e 2 ≤ e 4 ∧
    e 0 ≤ e 3 ∧ e 3 ≤ e 4 ∧
    IsGLB ({e 1, e 3} : Set X) (e 0) ∧
    IsGLB ({e 2, e 3} : Set X) (e 0) ∧
    IsLUB ({e 1, e 3} : Set X) (e 4) ∧
    IsLUB ({e 2, e 3} : Set X) (e 4)

/-- Agyingi and Gaba, arXiv:2611.32417v2, Problem 8.4, the more general question. -/
def wishpool_target_prop : Prop :=
  ∃ (X : Type) (d : X → X → ℝ),
    AgyingiGabaGeneralN5.BoundedT0 d ∧
    AgyingiGabaGeneralN5.QHyperconvex d ∧
    AgyingiGabaGeneralN5.ContainsPentagon d
