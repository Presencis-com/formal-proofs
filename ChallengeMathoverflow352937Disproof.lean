module

public import Mathlib

@[expose] public section

/-!
# Challenge: Disproof of MathOverflow 352937 (`exists_equivariant_flow`)

Negation of `FormalConjectures/Mathoverflow/352937.lean`
(`Mathoverflow352937.exists_equivariant_flow`) verbatim, using the exact
definitions `Mathoverflow352937.IsOpenInterval` and `Mathoverflow352937.SlabIso`.
-/

namespace Mathoverflow352937

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {G : Type*} [Group G] [MulAction G M]

/-- An open interval of `ℝ`: an open, nonempty, order-connected subset. -/
def IsOpenInterval (I : Set ℝ) : Prop :=
  IsOpen I ∧ I.Nonempty ∧ I.OrdConnected

/-- The `G`-bundles `f⁻¹(I) → I` and `f⁻¹(J) → J` are isomorphic: a `G`-equivariant
diffeomorphism `Φ : f⁻¹(I) → f⁻¹(J)` (with inverse `Ψ`) covering a diffeomorphism `φ : I → J`
(with inverse `ψ`) of the base intervals. -/
def SlabIso (f : M → ℝ) (I J : Set ℝ) : Prop :=
  ∃ (Φ Ψ : M → M) (φ ψ : ℝ → ℝ),
    MapsTo Φ (f ⁻¹' I) (f ⁻¹' J) ∧ MapsTo Ψ (f ⁻¹' J) (f ⁻¹' I) ∧
    (∀ x ∈ f ⁻¹' I, Ψ (Φ x) = x) ∧ (∀ y ∈ f ⁻¹' J, Φ (Ψ y) = y) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ (f ⁻¹' I) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Ψ (f ⁻¹' J) ∧
    (∀ g : G, ∀ x ∈ f ⁻¹' I, Φ (g • x) = g • Φ x) ∧
    MapsTo φ I J ∧ MapsTo ψ J I ∧ (∀ t ∈ I, ψ (φ t) = t) ∧ (∀ t ∈ J, φ (ψ t) = t) ∧
    ContDiffOn ℝ ∞ φ I ∧ ContDiffOn ℝ ∞ ψ J ∧
    (∀ x ∈ f ⁻¹' I, f (Φ x) = φ (f x))

/-- Disproof of MathOverflow 352937 (`exists_equivariant_flow`): there exists a connected smooth
2-manifold `M` (an open subset of `ℝ²` obtained by removing a discrete closed graph over `ℚ`),
a smooth Lie group action, and a smooth `G`-invariant submersion `f : M → ℝ` such that all open
interval slabs `f⁻¹(I)` and `f⁻¹(J)` are `G`-equivariantly diffeomorphic over `I ≃ J`, yet `f`
admits no smooth `G`-equivariant flow `Fl` with `f (Fl (t, x)) = f x + t`. -/
theorem not_exists_equivariant_flow :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (EG : Type) [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
      (G : Type) [Group G] [TopologicalSpace G] [ChartedSpace EG G]
      [LieGroup 𝓘(ℝ, EG) ∞ G] [T2Space G] [SecondCountableTopology G] [MulAction G M],
      ContMDiff (𝓘(ℝ, EG).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : G × M => p.1 • p.2) →
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
      (∀ (g : G) (x : M), f (g • x) = f x) →
      (∀ I J : Set ℝ, IsOpenInterval I → IsOpenInterval J → SlabIso (E := E) (G := G) f I J) →
      ∃ Fl : ℝ × M → M,
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ Fl ∧
        (∀ x, Fl (0, x) = x) ∧
        (∀ (s t : ℝ) (x : M), Fl (s, Fl (t, x)) = Fl (s + t, x)) ∧
        (∀ (t : ℝ) (x : M), f (Fl (t, x)) = f x + t) ∧
        (∀ (g : G) (t : ℝ) (x : M), Fl (t, g • x) = g • Fl (t, x))) := by
  sorry

end Mathoverflow352937
