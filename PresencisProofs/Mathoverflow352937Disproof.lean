module

public import Mathlib

@[expose] public section

/-!
# Disproof of MathOverflow 352937 (`exists_equivariant_flow`)

We disprove the open question from MathOverflow 352937 (`FormalConjectures/Mathoverflow/352937.lean`,
`Mathoverflow352937.exists_equivariant_flow`):

Fix a bijection `q : ℕ ≃ ℚ` and remove the discrete closed set `K = {(q n, n) | n : ℕ}` from `ℝ²`,
giving the connected smooth 2-manifold `M = ℝ² \ K`, equipped with the smooth submersion
`f(x, y) = x` and the trivial smooth action of the Lie group `G = ℝˣ`.

1. **No global flow:** Every irrational fiber `f⁻¹(√2) ≅ ℝ` is connected, whereas the rational
   fiber `f⁻¹(q 0) ≅ ℝ \ {0}` is disconnected; by the intermediate value theorem no continuous
   flow `Fl` can satisfy `f (Fl (t, x)) = f x + t`.
2. **Smooth Cantor back-and-forth (Franklin's theorem):** Any two open intervals `I, J ⊆ ℝ` are
   `C^∞`-diffeomorphic to `ℝ`, transporting `I ∩ ℚ` and `J ∩ ℚ` to countable dense subsets
   `A, B ⊂ ℝ`. Iterated compactly supported `C^∞` bump perturbations converge in every `C^k`
   norm to a global `C^∞` diffeomorphism `h : ℝ ≃ ℝ` with `h' ≥ 1/2` and `h '' A = B`, yielding
   a `C^∞` diffeomorphism `φ : I ≃ J` mapping `I ∩ ℚ` bijectively onto `J ∩ ℚ`.
3. **Locally-finite disjoint vertical isotopy:** For each `j` with `q j ∈ I`, let `m j` satisfy
   `q (m j) = φ (q j)`. The closed vertical intervals `Y j = [min j (m j) - 1/3, max j (m j) + 1/3]`
   satisfy `{j | (Y j ∩ (-∞, C]).Nonempty}.Finite` for every `C`, yielding pairwise disjoint
   locally finite closed rectangles `R j = [q j - ε j, q j + ε j] × Y j ⊂ I × ℝ`. On each `R j`,
   an explicit integral of two `ContDiffBump` functions gives a vertical `C^∞` diffeomorphism
   equal to `id` outside `R j` and mapping `(q j, j) ↦ (q j, m j)`. Gluing across `{R j}` and
   composing with `φ` in the base produces `SlabIso f I J` for all open intervals `I, J`.

Zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Mathoverflow352937

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Classical

section Definitions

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

end Definitions

namespace Counterexample

/-! ### Section 1: The punctured plane manifold `M` and non-existence of a flow -/

/-- A fixed enumeration of `ℚ` by `ℕ`. -/
noncomputable def qRat : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm

/-- The `n`-th rational viewed as a real number. -/
noncomputable def qR (n : ℕ) : ℝ := (qRat n : ℝ)

lemma qR_injective : Function.Injective qR := by
  intro a b h
  exact qRat.injective (Rat.cast_injective h)

lemma range_qR : Set.range qR = Set.range ((↑) : ℚ → ℝ) := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨qRat n, rfl⟩
  · rintro ⟨r, rfl⟩; exact ⟨qRat.symm r, by simp [qR]⟩

lemma dense_range_qR : Dense (Set.range qR) := by
  rw [range_qR]
  exact Rat.denseRange_cast

lemma sqrt_two_not_mem_range_qR (k : ℤ) : (k : ℝ) + Real.sqrt 2 ∉ Set.range qR := by
  rintro ⟨n, hn⟩
  dsimp [qR] at hn
  have h1 : Real.sqrt 2 = ((qRat n - (k : ℚ) : ℚ) : ℝ) := by
    push_cast
    linarith
  exact irrational_sqrt_two ⟨qRat n - k, h1.symm⟩

/-- The discrete closed puncture set `K = {(qR n, n) | n : ℕ} ⊂ ℝ × ℝ`. -/
def K : Set (ℝ × ℝ) := {p | ∃ n : ℕ, p = (qR n, (n : ℝ))}

lemma mem_K_iff {p : ℝ × ℝ} : p ∈ K ↔ ∃ n : ℕ, p = (qR n, (n : ℝ)) := Iff.rfl

lemma isClosed_K : IsClosed K := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x₀, y₀⟩ hnot
  let strip : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (y₀ - 1 / 2) (y₀ + 1 / 2)
  have hstrip_open : IsOpen strip := isOpen_univ.prod isOpen_Ioo
  have hmem_strip : (x₀, y₀) ∈ strip := by
    refine ⟨trivial, by linarith, by linarith⟩
  by_cases hhit : ∃ n : ℕ, (n : ℝ) ∈ Set.Ioo (y₀ - 1 / 2) (y₀ + 1 / 2)
  · rcases hhit with ⟨n₀, hn₀⟩
    refine ⟨strip \ {(qR n₀, (n₀ : ℝ))}, ?_, hstrip_open.sdiff isClosed_singleton, ?_⟩
    · rintro ⟨x, y⟩ ⟨hxy_strip, hne⟩ ⟨m, hm⟩
      have hy_eq : y = (m : ℝ) := congrArg Prod.snd hm
      have hy_m : (m : ℝ) ∈ Set.Ioo (y₀ - 1 / 2) (y₀ + 1 / 2) := hy_eq ▸ hxy_strip.2
      have hdiff : |((m : ℝ) - (n₀ : ℝ))| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hn₀.1, hn₀.2, hy_m.1, hy_m.2]
      have hmn : m = n₀ := by
        by_contra hne_mn
        rcases lt_or_gt_of_ne hne_mn with hlt | hgt
        · have : (m : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [(abs_lt.mp hdiff).1]
        · have : (n₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [(abs_lt.mp hdiff).2]
      subst hmn
      exact hne hm
    · refine ⟨hmem_strip, ?_⟩
      intro heq
      exact hnot ⟨n₀, heq⟩
  · refine ⟨strip, ?_, hstrip_open, hmem_strip⟩
    rintro ⟨x, y⟩ hxy ⟨m, hm⟩
    have hy_eq : y = (m : ℝ) := congrArg Prod.snd hm
    have hy_m : (m : ℝ) ∈ Set.Ioo (y₀ - 1 / 2) (y₀ + 1 / 2) := hy_eq ▸ hxy.2
    exact hhit ⟨m, hy_m⟩

/-- Open subset `U = ℝ² \ K` of `ℝ × ℝ`. -/
def U : TopologicalSpace.Opens (ℝ × ℝ) := ⟨Kᶜ, isClosed_K.isOpen_compl⟩

/-- The punctured plane smooth 2-manifold `M = ℝ² \ K`. -/
abbrev M : Type := U

lemma not_mem_K_of_snd_neg {x y : ℝ} (hy : y < 0) : (x, y) ∉ K := by
  rintro ⟨n, hn⟩
  have : y = (n : ℝ) := congrArg Prod.snd hn
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma not_mem_K_of_irr {x y : ℝ} (hx : x ∉ Set.range qR) : (x, y) ∉ K := by
  rintro ⟨n, hn⟩
  exact hx ⟨n, (congrArg Prod.fst hn).symm⟩

/-- Basepoint `(0, -1) ∈ M`. -/
def basePt : M := ⟨(0, -1), not_mem_K_of_snd_neg (by norm_num)⟩

/-- Straight-line path in `M` between two points whose joining segment avoids `K`. -/
noncomputable def segPath (p q : M)
    (hseg : ∀ t : unitInterval, (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1 ∉ K) : Path p q where
  toFun t := ⟨(1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1, hseg t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := by ext <;> simp
  target' := by ext <;> simp

lemma joined_to_basePt (p : M) : Joined p basePt := by
  rcases p with ⟨⟨x, y⟩, hp⟩
  have hex : ∃ ξ : ℝ, ξ ∉ Set.range qR ∧
      ∀ t : unitInterval, ((1 - (t : ℝ)) * x + (t : ℝ) * ξ, y) ∉ K := by
    by_cases hyN : ∃ n : ℕ, y = (n : ℝ)
    · rcases hyN with ⟨n, rfl⟩
      have hxne : x ≠ qR n := by
        intro h; exact hp ⟨n, by simp [h]⟩
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · obtain ⟨k, hk⟩ := exists_int_lt (x - Real.sqrt 2)
        refine ⟨(k : ℝ) + Real.sqrt 2, sqrt_two_not_mem_range_qR k, fun t ⟨m, hm⟩ => ?_⟩
        have hmn_r : (n : ℝ) = (m : ℝ) := congrArg Prod.snd hm
        have hmn : m = n := by exact_mod_cast hmn_r.symm
        subst hmn
        have hxf : (1 - (t : ℝ)) * x + (t : ℝ) * ((k : ℝ) + Real.sqrt 2) = qR m :=
          congrArg Prod.fst hm
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hle : (1 - (t : ℝ)) * x + (t : ℝ) * ((k : ℝ) + Real.sqrt 2) ≤ x := by nlinarith
        linarith
      · obtain ⟨k, hk⟩ := exists_int_gt (x - Real.sqrt 2)
        refine ⟨(k : ℝ) + Real.sqrt 2, sqrt_two_not_mem_range_qR k, fun t ⟨m, hm⟩ => ?_⟩
        have hmn_r : (n : ℝ) = (m : ℝ) := congrArg Prod.snd hm
        have hmn : m = n := by exact_mod_cast hmn_r.symm
        subst hmn
        have hxf : (1 - (t : ℝ)) * x + (t : ℝ) * ((k : ℝ) + Real.sqrt 2) = qR m :=
          congrArg Prod.fst hm
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hge : x ≤ (1 - (t : ℝ)) * x + (t : ℝ) * ((k : ℝ) + Real.sqrt 2) := by nlinarith
        linarith
    · refine ⟨(0 : ℤ) + Real.sqrt 2, sqrt_two_not_mem_range_qR 0, fun t ⟨m, hm⟩ => ?_⟩
      exact hyN ⟨m, congrArg Prod.snd hm⟩
  rcases hex with ⟨ξ, hξ_irr, hseg1⟩
  let p1 : M := ⟨(ξ, y), not_mem_K_of_irr hξ_irr⟩
  let p2 : M := ⟨(ξ, -1), not_mem_K_of_irr hξ_irr⟩
  have h1 : Joined ⟨(x, y), hp⟩ p1 := ⟨segPath ⟨(x, y), hp⟩ p1 (by
    intro t
    change (1 - (t : ℝ)) • (x, y) + (t : ℝ) • (ξ, y) ∉ K
    have : (1 - (t : ℝ)) • (x, y) + (t : ℝ) • (ξ, y) =
        ((1 - (t : ℝ)) * x + (t : ℝ) * ξ, y) := by
      ext
      · simp
      · simp; ring
    rw [this]; exact hseg1 t)⟩
  have h2 : Joined p1 p2 := ⟨segPath p1 p2 (by
    intro t
    change (1 - (t : ℝ)) • (ξ, y) + (t : ℝ) • (ξ, (-1 : ℝ)) ∉ K
    have : (1 - (t : ℝ)) • (ξ, y) + (t : ℝ) • (ξ, (-1 : ℝ)) =
        (ξ, (1 - (t : ℝ)) * y + (t : ℝ) * (-1)) := by
      ext
      · simp; ring
      · simp
    rw [this]; exact not_mem_K_of_irr hξ_irr)⟩
  have h3 : Joined p2 basePt := ⟨segPath p2 basePt (by
    intro t
    change (1 - (t : ℝ)) • (ξ, (-1 : ℝ)) + (t : ℝ) • ((0 : ℝ), (-1 : ℝ)) ∉ K
    have : (1 - (t : ℝ)) • (ξ, (-1 : ℝ)) + (t : ℝ) • ((0 : ℝ), (-1 : ℝ)) =
        ((1 - (t : ℝ)) * ξ, -1) := by
      ext
      · simp
      · simp; ring
    rw [this]; exact not_mem_K_of_snd_neg (by norm_num))⟩
  exact (h1.trans h2).trans h3

instance instPathConnectedSpaceM : PathConnectedSpace M :=
  ⟨⟨basePt⟩, fun x y => (joined_to_basePt x).trans (joined_to_basePt y).symm⟩

instance instConnectedSpaceM : ConnectedSpace M := inferInstance

/-- The smooth submersion `f : M → ℝ`, `f (x, y) = x`. -/
def fProj (p : M) : ℝ := p.1.1

lemma contMDiff_fProj : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fProj := by
  have hval : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Subtype.val : M → ℝ × ℝ) :=
    contMDiff_subtype_val
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) :=
    contDiff_fst.contMDiff
  exact hfst.comp hval

/-- No smooth (in fact, no continuous) flow on `M` can shift `fProj` by `t`. -/
lemma no_flow_on_M :
    ¬ ∃ Fl : ℝ × M → M,
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ Fl ∧
        (∀ x, Fl (0, x) = x) ∧
        (∀ (s t : ℝ) (x : M), Fl (s, Fl (t, x)) = Fl (s + t, x)) ∧
        (∀ (t : ℝ) (x : M), fProj (Fl (t, x)) = fProj x + t) := by
  rintro ⟨Fl, hFl_mdiff, hFl0, hFl_add, hFl_f⟩
  have hFl_cont : Continuous Fl := hFl_mdiff.continuous
  let c : ℝ := qR 0 - Real.sqrt 2
  let emb : ℝ → M := fun y =>
    ⟨(Real.sqrt 2, y), not_mem_K_of_irr (by simpa using sqrt_two_not_mem_range_qR 0)⟩
  have hemb_cont : Continuous emb := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.prodMk continuous_id
  let g : ℝ → ℝ := fun y => (Fl (c, emb y)).1.2
  have hg_cont : Continuous g :=
    continuous_snd.comp (continuous_subtype_val.comp (hFl_cont.comp (continuous_const.prodMk hemb_cont)))
  have hg_ne_zero : ∀ y : ℝ, g y ≠ 0 := by
    intro y hy0
    have hfst : (Fl (c, emb y)).1.1 = qR 0 := by
      have := hFl_f c (emb y)
      simp only [fProj, emb, c] at this
      linarith
    have hmemK : (Fl (c, emb y)).1 ∈ K := by
      refine ⟨0, ?_⟩
      ext
      · exact hfst
      · simpa [g] using hy0
    exact (Fl (c, emb y)).2 hmemK
  let qNeg : M := ⟨(qR 0, -1), not_mem_K_of_snd_neg (by norm_num)⟩
  let qPos : M := ⟨(qR 0, 1), by
    rintro ⟨n, hn⟩
    have h1 : (1 : ℝ) = (n : ℝ) := congrArg Prod.snd hn
    have hn1 : n = 1 := by exact_mod_cast h1.symm
    subst hn1
    have hq : qR 0 = qR 1 := congrArg Prod.fst hn
    exact absurd (qR_injective hq) (by decide)⟩
  let pNeg : M := Fl (-c, qNeg)
  let pPos : M := Fl (-c, qPos)
  have hpNeg_eq : emb pNeg.1.2 = pNeg := by
    apply Subtype.ext
    apply Prod.ext
    · have := hFl_f (-c) qNeg
      simp only [fProj, qNeg, c] at this
      simp only [emb, pNeg]
      linarith
    · rfl
  have hpPos_eq : emb pPos.1.2 = pPos := by
    apply Subtype.ext
    apply Prod.ext
    · have := hFl_f (-c) qPos
      simp only [fProj, qPos, c] at this
      simp only [emb, pPos]
      linarith
    · rfl
  have hgNeg : g pNeg.1.2 = -1 := by
    simp only [g, hpNeg_eq, pNeg, hFl_add, add_neg_cancel, hFl0, qNeg]
  have hgPos : g pPos.1.2 = 1 := by
    simp only [g, hpPos_eq, pPos, hFl_add, add_neg_cancel, hFl0, qPos]
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (g pNeg.1.2) (g pPos.1.2) := by
    rw [hgNeg, hgPos]
    exact Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
  obtain ⟨y₀, _, hy₀⟩ := intermediate_value_uIcc hg_cont.continuousOn h0_mem
  exact hg_ne_zero y₀ hy₀

/-! ### Section 2: Open intervals of `ℝ` are `C^∞`-diffeomorphic to `ℝ` -/

lemma openInterval_diffeo_univ {I : Set ℝ} (hI : IsOpenInterval I) :
    ∃ (α β : ℝ → ℝ),
      MapsTo α I univ ∧ MapsTo β univ I ∧
      (∀ x ∈ I, β (α x) = x) ∧ (∀ y : ℝ, α (β y) = y) ∧
      ContDiffOn ℝ ∞ α I ∧ ContDiff ℝ ∞ β := by
  rcases hI with ⟨hopen, hne, hord⟩
  by_cases hbb : BddBelow I
  · by_cases hba : BddAbove I
    · -- Bounded open interval I = Ioo a b
      let a := sInf I
      let b := sSup I
      have hI_eq : I = Set.Ioo a b := by
        ext x
        constructor
        · intro hx
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
          have h1 : x - ε / 2 ∈ I := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith)
          have h2 : x + ε / 2 ∈ I := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith)
          exact ⟨lt_of_le_of_lt (csInf_le hbb h1) (by linarith),
            lt_of_lt_of_le (by linarith) (le_csSup hba h2)⟩
        · rintro ⟨hax, hxb⟩
          obtain ⟨u, huI, hua⟩ := exists_lt_of_csInf_lt hne hax
          obtain ⟨v, hvI, hvb⟩ := exists_lt_of_lt_csSup hne hxb
          exact hord.out huI hvI ⟨le_of_lt hua, le_of_lt hvb⟩
      obtain ⟨x₀, hx₀⟩ := hne
      have hab : a < b := by
        rw [hI_eq] at hx₀
        exact lt_trans hx₀.1 hx₀.2
      refine ⟨fun x => Real.log ((x - a) / (b - x)),
        fun y => (a + b * Real.exp y) / (1 + Real.exp y),
        mapsTo_univ _ _, ?_, ?_, ?_, ?_, ?_⟩
      · intro y _
        rw [hI_eq]
        have he : 0 < Real.exp y := Real.exp_pos y
        have hd : 0 < 1 + Real.exp y := by linarith
        constructor
        · rw [lt_div_iff₀ hd]; nlinarith
        · rw [div_lt_iff₀ hd]; nlinarith
      · intro x hx
        dsimp only
        rw [hI_eq] at hx
        have h1 : 0 < x - a := sub_pos.mpr hx.1
        have h2 : 0 < b - x := sub_pos.mpr hx.2
        have hpos : 0 < (x - a) / (b - x) := div_pos h1 h2
        rw [Real.exp_log hpos]
        have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
        have hden : 1 + (x - a) / (b - x) ≠ 0 := by linarith
        field_simp [h2.ne', hden, hba_ne]
        ring
      · intro y
        dsimp only
        have he : 0 < Real.exp y := Real.exp_pos y
        have hd : 0 < 1 + Real.exp y := by linarith
        have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
        have hden2 : b - (a + b * Real.exp y) / (1 + Real.exp y) ≠ 0 := by
          have hlt : (a + b * Real.exp y) / (1 + Real.exp y) < b := by
            rw [div_lt_iff₀ hd]; nlinarith
          linarith
        have hrat : ((a + b * Real.exp y) / (1 + Real.exp y) - a) /
            (b - (a + b * Real.exp y) / (1 + Real.exp y)) = Real.exp y := by
          rw [div_eq_iff hden2]
          field_simp [hd.ne']
          ring
        rw [hrat, Real.log_exp]
      · intro x hx
        rw [hI_eq] at hx
        have h1 : 0 < x - a := sub_pos.mpr hx.1
        have h2 : 0 < b - x := sub_pos.mpr hx.2
        have hdiv : ContDiffAt ℝ ∞ (fun t => (t - a) / (b - t)) x :=
          (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_const.sub contDiffAt_id) h2.ne'
        exact (hdiv.log (div_pos h1 h2).ne').contDiffWithinAt
      · refine (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).div
          (contDiff_const.add Real.contDiff_exp) (fun y => (by linarith [Real.exp_pos y]))
    · -- Right half-line I = Ioi a
      let a := sInf I
      have hI_eq : I = Set.Ioi a := by
        ext x
        constructor
        · intro hx
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
          have h1 : x - ε / 2 ∈ I := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith)
          exact lt_of_le_of_lt (csInf_le hbb h1) (by linarith)
        · intro hax
          obtain ⟨u, huI, hua⟩ := exists_lt_of_csInf_lt hne hax
          rw [not_bddAbove_iff] at hba
          obtain ⟨v, hvI, hxv⟩ := hba x
          exact hord.out huI hvI ⟨le_of_lt hua, le_of_lt hxv⟩
      refine ⟨fun x => Real.log (x - a), fun y => a + Real.exp y,
        mapsTo_univ _ _, ?_, ?_, ?_, ?_, ?_⟩
      · intro y _; rw [hI_eq]; simp [Real.exp_pos y]
      · intro x hx
        dsimp only
        rw [hI_eq] at hx
        rw [Real.exp_log (sub_pos.mpr hx)]
        ring
      · intro y; simp [Real.log_exp]
      · intro x hx
        rw [hI_eq] at hx
        exact ((contDiffAt_id.sub contDiffAt_const).log (sub_pos.mpr hx).ne').contDiffWithinAt
      · exact contDiff_const.add Real.contDiff_exp
  · by_cases hba : BddAbove I
    · -- Left half-line I = Iio b
      let b := sSup I
      have hI_eq : I = Set.Iio b := by
        ext x
        constructor
        · intro hx
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
          have h2 : x + ε / 2 ∈ I := hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith)
          exact lt_of_lt_of_le (by linarith) (le_csSup hba h2)
        · intro hxb
          obtain ⟨v, hvI, hvb⟩ := exists_lt_of_lt_csSup hne hxb
          rw [not_bddBelow_iff] at hbb
          obtain ⟨u, huI, hux⟩ := hbb x
          exact hord.out huI hvI ⟨le_of_lt hux, le_of_lt hvb⟩
      refine ⟨fun x => -Real.log (b - x), fun y => b - Real.exp (-y),
        mapsTo_univ _ _, ?_, ?_, ?_, ?_, ?_⟩
      · intro y _; rw [hI_eq]; simp [Real.exp_pos (-y)]
      · intro x hx
        dsimp only
        rw [hI_eq] at hx
        simp [Real.exp_log (sub_pos.mpr hx)]
      · intro y; simp [Real.log_exp]
      · intro x hx
        rw [hI_eq] at hx
        exact (((contDiffAt_const.sub contDiffAt_id).log (sub_pos.mpr hx).ne').neg).contDiffWithinAt
      · exact contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)
    · -- Whole line I = univ
      have hI_eq : I = univ := by
        ext x
        simp only [mem_univ, iff_true]
        rw [not_bddBelow_iff] at hbb
        rw [not_bddAbove_iff] at hba
        obtain ⟨u, huI, hux⟩ := hbb x
        obtain ⟨v, hvI, hxv⟩ := hba x
        exact hord.out huI hvI ⟨le_of_lt hux, le_of_lt hxv⟩
      exact ⟨id, id, mapsTo_univ _ _, by rw [hI_eq]; exact mapsTo_univ _ _,
        fun _ _ => rfl, fun _ => rfl, contDiff_id.contDiffOn, contDiff_id⟩

/-! ### Section 3: `C^∞` Cantor back-and-forth (Franklin's theorem) -/

lemma contDiff_iteratedDeriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]
  exact hf.iterate_deriv k

lemma iteratedDeriv_add_const_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (c : ℝ) : ∀ k : ℕ, ∀ x : ℝ,
      iteratedDeriv k (fun t => f t + c * g t) x =
        iteratedDeriv k f x + c * iteratedDeriv k g x := by
  intro k
  induction k with
  | zero => intro x; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro x
    have heq : iteratedDeriv k (fun t => f t + c * g t) =
        fun t => iteratedDeriv k f t + c * iteratedDeriv k g t := funext ih
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, heq]
    have hdf : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      (contDiff_iteratedDeriv_infty hf k).differentiable (by simp) x
    have hdg : DifferentiableAt ℝ (iteratedDeriv k g) x :=
      (contDiff_iteratedDeriv_infty hg k).differentiable (by simp) x
    rw [deriv_fun_add hdf (hdg.const_mul c), deriv_const_mul c hdg]

lemma dist_telescope (f : ℕ → ℝ) (n : ℕ) :
    ∀ d : ℕ, dist (f (n + d)) (f n) ≤ ∑ j ∈ Finset.range d, dist (f (n + j + 1)) (f (n + j)) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    calc dist (f (n + d + 1)) (f n)
        ≤ dist (f (n + d + 1)) (f (n + d)) + dist (f (n + d)) (f n) := dist_triangle _ _ _
      _ ≤ dist (f (n + d + 1)) (f (n + d)) +
          ∑ j ∈ Finset.range d, dist (f (n + j + 1)) (f (n + j)) := by linarith
      _ = ∑ j ∈ Finset.range d, dist (f (n + j + 1)) (f (n + j)) +
          dist (f (n + d + 1)) (f (n + d)) := add_comm _ _

/-- If `h n : ℝ → ℝ` are `C^∞` and `dist (iteratedDeriv k (h (n+1)) x) (iteratedDeriv k (h n) x) ≤ (1/2)^(n+2)`
for all `k ≤ n + 1`, then `h n` converges pointwise together with all derivatives to a `C^∞`
function `H : ℝ → ℝ`. -/
lemma contDiff_of_uniform_iteratedDeriv (h : ℕ → ℝ → ℝ)
    (hsm : ∀ n, ContDiff ℝ ∞ (h n))
    (hstep : ∀ k n, k ≤ n + 1 → ∀ x : ℝ,
      dist (iteratedDeriv k (h (n + 1)) x) (iteratedDeriv k (h n) x) ≤ (1 / 2 : ℝ) ^ (n + 2)) :
    ∃ H : ℝ → ℝ,
      ContDiff ℝ ∞ H ∧
      (∀ x, Tendsto (fun n => h n x) atTop (𝓝 (H x))) ∧
      (∀ x, Tendsto (fun n => deriv (h n) x) atTop (𝓝 (deriv H x))) := by
  let u : ℕ → ℕ → ℝ → ℝ := fun k n => iteratedDeriv k (h n)
  have htail : ∀ k n m, k ≤ n → n ≤ m → ∀ x : ℝ,
      dist (u k m x) (u k n x) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro k n m hkn hnm x
    have hm : m = n + (m - n) := by omega
    rw [hm]
    calc dist (u k (n + (m - n)) x) (u k n x)
        ≤ ∑ j ∈ Finset.range (m - n), dist (u k (n + j + 1) x) (u k (n + j) x) :=
          dist_telescope (fun i => u k i x) n (m - n)
      _ ≤ ∑ j ∈ Finset.range (m - n), (1 / 2 : ℝ) ^ (n + j + 2) := by
          refine Finset.sum_le_sum fun j _ => hstep k (n + j) (by omega) x
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
          have hfactor : ∑ j ∈ Finset.range (m - n), (1 / 2 : ℝ) ^ (n + j + 2) =
              (1 / 2 : ℝ) ^ (n + 2) * ∑ j ∈ Finset.range (m - n), (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← pow_add]; congr 1; omega
          rw [hfactor]
          have hs : ∑ j ∈ Finset.range (m - n), (1 / 2 : ℝ) ^ j ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hrew : ((1 / 2 : ℝ) ^ (m - n) - 1) / (1 / 2 - 1) =
                2 - 2 * (1 / 2 : ℝ) ^ (m - n) := by ring
            rw [hrew]
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m - n) := by positivity
            linarith
          have hp : 0 ≤ (1 / 2 : ℝ) ^ (n + 2) := by positivity
          calc (1 / 2 : ℝ) ^ (n + 2) * ∑ j ∈ Finset.range (m - n), (1 / 2 : ℝ) ^ j
              ≤ (1 / 2 : ℝ) ^ (n + 2) * 2 := mul_le_mul_of_nonneg_left hs hp
            _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hcauchy : ∀ k x, CauchySeq (fun n => u k n x) := by
    intro k x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨max k N, fun m hm n hn => ?_⟩
    wlog hnm : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hnm)
    have hkn : k ≤ n := le_trans (le_max_left k N) hn
    have hNn : N ≤ n := le_trans (le_max_right k N) hn
    calc dist (u k m x) (u k n x)
        ≤ (1 / 2 : ℝ) ^ (n + 1) := htail k n m hkn hnm x
      _ ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < ε := hN
  choose g htend_pt using fun k x => cauchySeq_tendsto_of_complete (hcauchy k x)
  have hbound_lim : ∀ k n, k ≤ n → ∀ x : ℝ, dist (g k x) (u k n x) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro k n hkn x
    have ht : Tendsto (fun m => dist (u k m x) (u k n x)) atTop (𝓝 (dist (g k x) (u k n x))) :=
      (htend_pt k x).dist tendsto_const_nhds
    exact le_of_tendsto ht (eventually_atTop.mpr ⟨n, fun m hnm => htail k n m hkn hnm x⟩)
  have htend_unif : ∀ k, TendstoUniformly (u k) (g k) atTop := by
    intro k
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine eventually_atTop.mpr ⟨max k N, fun n hn x => ?_⟩
    have hkn : k ≤ n := le_trans (le_max_left k N) hn
    have hNn : N ≤ n := le_trans (le_max_right k N) hn
    calc dist (g k x) (u k n x)
        ≤ (1 / 2 : ℝ) ^ (n + 1) := hbound_lim k n hkn x
      _ ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < ε := hN
  have hhasDeriv : ∀ k x, HasDerivAt (g k) (g (k + 1) x) x := by
    intro k x
    refine hasDerivAt_of_tendstoUniformly (htend_unif (k + 1)) ?_ (htend_pt k) x
    refine Eventually.of_forall fun n z => ?_
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k (h n)) z :=
      (contDiff_iteratedDeriv_infty (hsm n) k).differentiable (by simp) z
    have hEq : deriv (iteratedDeriv k (h n)) z = iteratedDeriv (k + 1) (h n) z := by
      rw [iteratedDeriv_succ]
    simpa [u, hEq] using hdiff.hasDerivAt
  have hderiv_eq : ∀ k, deriv (g k) = g (k + 1) := by
    intro k; ext x; exact (hhasDeriv k x).deriv
  have hdiff_g : ∀ k, Differentiable ℝ (g k) :=
    fun k x => (hhasDeriv k x).differentiableAt
  have hcontDiff_nat : ∀ m : ℕ, ∀ k : ℕ, ContDiff ℝ m (g k) := by
    intro m
    induction m with
    | zero =>
      intro k
      exact contDiff_zero.mpr (hdiff_g k).continuous
    | succ m ih =>
      intro k
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨hdiff_g k, by simp, by rw [hderiv_eq k]; exact ih (k + 1)⟩
  refine ⟨g 0, contDiff_infty.mpr (fun m => hcontDiff_nat m 0), ?_, ?_⟩
  · intro x
    simpa [u, iteratedDeriv_zero] using htend_pt 0 x
  · intro x
    rw [hderiv_eq 0]
    simpa [u, iteratedDeriv_one] using htend_pt 1 x

/-- A `C^∞` map `H : ℝ → ℝ` with `deriv H x ≥ 1/2` everywhere is a global `C^∞` diffeomorphism. -/
lemma contDiff_inv_of_deriv_ge_half {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hderiv : ∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv H x) :
    ∃ Hinv : ℝ → ℝ,
      (∀ x, Hinv (H x) = x) ∧ (∀ y, H (Hinv y) = y) ∧ ContDiff ℝ ∞ Hinv := by
  have hdiff : Differentiable ℝ H := hH.differentiable (by simp)
  have hmono : StrictMono H := strictMono_of_deriv_pos fun x => by linarith [hderiv x]
  have hge : ∀ x ≥ 0, H 0 + x / 2 ≤ H x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope H hpos
        (hdiff.continuous.continuousOn) (fun z _ => (hdiff z).differentiableWithinAt)
      have h1 := hderiv c
      rw [hc, sub_zero, le_div_iff₀ hpos] at h1
      linarith
  have hle : ∀ x ≤ 0, H x ≤ H 0 + x / 2 := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hneg
    · simp
    · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope H hneg
        (hdiff.continuous.continuousOn) (fun z _ => (hdiff z).differentiableWithinAt)
      have h1 := hderiv c
      rw [hc, zero_sub] at h1
      have hpos : 0 < -x := neg_pos.mpr hneg
      have h1' : (1 / 2 : ℝ) ≤ (H 0 - H x) / (-x) := by
        have : (H 0 - H x) / (-x) = (H x - H 0) / x := by
          field_simp [hneg.ne, hpos.ne']; ring
        linarith
      rw [le_div_iff₀ hpos] at h1'
      linarith
  have hsurj : Function.Surjective H := by
    intro y
    let M := max (2 * |y - H 0|) 1
    have hM : 0 ≤ M := by positivity
    have hlo : H (-M) ≤ y := by
      have h1 := hle (-M) (by linarith)
      have h2 : |y - H 0| ≤ M / 2 := by
        have : 2 * |y - H 0| ≤ M := le_max_left _ _
        linarith
      linarith [(abs_le.mp h2).1]
    have hhi : y ≤ H M := by
      have h1 := hge M hM
      have h2 : |y - H 0| ≤ M / 2 := by
        have : 2 * |y - H 0| ≤ M := le_max_left _ _
        linarith
      linarith [(abs_le.mp h2).2]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M)
      hdiff.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  let Hinv : ℝ → ℝ := Function.surjInv hsurj
  have hright : ∀ y, H (Hinv y) = y := Function.surjInv_eq hsurj
  have hleft : ∀ x, Hinv (H x) = x := fun x => hmono.injective (hright (H x))
  have hinv_sm : ContDiff ℝ ∞ Hinv := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := Hinv y
    have hxy : H x = y := hright y
    have hpos : deriv H x ≠ 0 := by linarith [hderiv x]
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv H x) hpos)
    have hf' : HasFDerivAt H (f' : ℝ →L[ℝ] ℝ) x := by
      have hd := (hdiff x).hasDerivAt.hasFDerivAt
      convert hd using 1
      ext
      simp [f', ContinuousLinearEquiv.unitsEquivAut]
    have hloc := hH.contDiffAt.to_localInverse hf' (by simp)
    have hev : (hH.contDiffAt.localInverse hf' (by simp)) =ᶠ[𝓝 (H x)] Hinv := by
      filter_upwards [(hH.contDiffAt.hasStrictFDerivAt hf' (by simp)).eventually_right_inverse]
        with z hz
      apply hmono.injective
      dsimp only [ContDiffAt.localInverse]
      rw [hz, hright]
    rw [← hxy]
    exact hloc.congr_of_eventuallyEq hev.symm
  exact ⟨Hinv, hleft, hright, hinv_sm⟩

/-- Smooth bound on `iteratedDeriv k (ρ ∘ h)` for `k ≤ N` when `ρ` has compact support and `h` is
a smooth homeomorphism with `h' ≥ 1/2`. -/
lemma exists_bound_iteratedDeriv_comp {ρ h : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ_supp : HasCompactSupport ρ) (hh : ContDiff ℝ ∞ h)
    (hderiv : ∀ x, (1 / 2 : ℝ) ≤ deriv h x) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ N, ∀ x : ℝ, ‖iteratedDeriv k (ρ ∘ h) x‖ ≤ M := by
  obtain ⟨hinv, hleft, hright, hinv_sm⟩ := contDiff_inv_of_deriv_ge_half hh hderiv
  have hcomp_supp : HasCompactSupport (ρ ∘ h) := by
    have hK : IsCompact (hinv '' tsupport ρ) :=
      hρ_supp.isCompact.image hinv_sm.continuous
    refine HasCompactSupport.of_support_subset_isCompact hK ?_
    intro x hx
    have hmem : h x ∈ Function.support ρ := hx
    exact ⟨h x, subset_tsupport ρ hmem, hleft x⟩
  have hbound_k : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ x : ℝ, ‖iteratedDeriv k (ρ ∘ h) x‖ ≤ Mk := by
    intro k
    have hsmk : ContDiff ℝ ∞ (ρ ∘ h) := hρ.comp hh
    have hcont : Continuous (iteratedDeriv k (ρ ∘ h)) :=
      (contDiff_iteratedDeriv_infty hsmk k).continuous
    have hsupp_k : HasCompactSupport (iteratedDeriv k (ρ ∘ h)) := by
      have hsub : ∀ j : ℕ, tsupport (iteratedDeriv j (ρ ∘ h)) ⊆ tsupport (ρ ∘ h) := by
        intro j
        induction j with
        | zero => simp [iteratedDeriv_zero]
        | succ j ih =>
          rw [iteratedDeriv_succ]
          exact Subset.trans tsupport_deriv_subset ih
      exact HasCompactSupport.of_support_subset_isCompact hcomp_supp.isCompact
        (Subset.trans (subset_tsupport _) (hsub k))
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hsupp_k
    exact ⟨max C 0, le_max_right _ _, fun x => le_trans (hC x) (le_max_left _ _)⟩
  choose Mk hMk0 hMk using hbound_k
  refine ⟨∑ k ∈ Finset.range (N + 1), Mk k, Finset.sum_nonneg fun k _ => hMk0 k, ?_⟩
  intro k hk x
  exact le_trans (hMk k x)
    (Finset.single_le_sum (fun j _ => hMk0 j) (Finset.mem_range.mpr (by omega)))

/-- Smooth Cantor back-and-forth state at step `n`. -/
structure CantorState (A B : Set ℝ) (n : ℕ) where
  h : ℝ → ℝ
  F : Finset ℝ
  hsm : ContDiff ℝ ∞ h
  hderiv : ∀ x, (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (n + 1) ≤ deriv h x
  hFA : ∀ a ∈ F, a ∈ A
  hFB : ∀ a ∈ F, h a ∈ B

/-- Given two countable dense subsets `A, B ⊂ ℝ`, there is a `C^∞` diffeomorphism `H : ℝ ≃ ℝ`
with `H '' A = B`. -/
lemma smooth_cantor_diffeo {A B : Set ℝ}
    (hAc : A.Countable) (hAd : Dense A) (hBc : B.Countable) (hBd : Dense B) :
    ∃ (H Hinv : ℝ → ℝ),
      (∀ x, Hinv (H x) = x) ∧ (∀ y, H (Hinv y) = y) ∧
      ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ Hinv ∧
      (∀ x, x ∈ A ↔ H x ∈ B) := by
  have hAne : A.Nonempty := hAd.nonempty
  have hBne : B.Nonempty := hBd.nonempty
  obtain ⟨aEnum, haSurj⟩ := hAc.exists_surjective hAne
  obtain ⟨bEnum, hbSurj⟩ := hBc.exists_surjective hBne
  have hstep_exists : ∀ (n : ℕ) (s : CantorState A B n),
      ∃ s' : CantorState A B (n + 1),
        s.F ⊆ s'.F ∧
        (∀ a ∈ s.F, s'.h a = s.h a) ∧
        (∀ k ≤ n + 1, ∀ x, dist (iteratedDeriv k s'.h x) (iteratedDeriv k s.h x) ≤
          (1 / 2 : ℝ) ^ (n + 2)) ∧
        (Even n → (aEnum (n / 2) : ℝ) ∈ s'.F) ∧
        (Odd n → ∃ a ∈ s'.F, s'.h a = (bEnum (n / 2) : ℝ)) := by
    intro n s
    have hderiv_half : ∀ x, (1 / 2 : ℝ) ≤ deriv s.h x := fun x => by
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
      linarith [s.hderiv x]
    have hinj : Function.Injective s.h :=
      (strictMono_of_deriv_pos fun x => by linarith [hderiv_half x]).injective
    by_cases heven : Even n
    · -- Even step: match astar = (aEnum (n / 2) : ℝ)
      let astar : ℝ := (aEnum (n / 2) : ℝ)
      by_cases hmem : astar ∈ s.F
      · refine ⟨⟨s.h, s.F, s.hsm, fun x => ?_, s.hFA, s.hFB⟩,
          Subset.rfl, fun _ _ => rfl, fun _ _ _ => by simp,
          fun _ => hmem, fun hodd => absurd heven (Nat.not_even_iff_odd.mpr hodd)⟩
        have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [s.hderiv x]
      · let x₀ : ℝ := s.h astar
        have hx₀_not : x₀ ∉ s.F.image s.h := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨p, hpF, hpx⟩
          exact hmem (hinj hpx ▸ hpF)
        have hr_ex : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ s.F.image s.h, r ≤ dist y x₀ := by
          by_cases hneF : (s.F.image s.h).Nonempty
          · let r := (s.F.image s.h).inf' hneF (fun y => dist y x₀)
            have hr_pos : 0 < r := by
              rw [Finset.lt_inf'_iff]
              intro y hy
              exact dist_pos.mpr fun heq => hx₀_not (heq ▸ hy)
            exact ⟨r, hr_pos, fun y hy => Finset.inf'_le (fun z => dist z x₀) hy⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hneF
            exact ⟨1, zero_lt_one, by simp [hneF]⟩
        rcases hr_ex with ⟨r, hr_pos, hr_sep⟩
        let ρ : ContDiffBump x₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
        obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedDeriv_comp (ρ.contDiff (n := (⊤ : ℕ∞)))
          ρ.hasCompactSupport s.hsm hderiv_half (n + 1)
        let δ : ℝ := min (r / 4) ((1 / 2 : ℝ) ^ (n + 2) / (1 + M))
        have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by positivity) (by linarith))
        obtain ⟨y, hyB, hy_dist⟩ := Metric.mem_closure_iff.mp (hBd x₀) δ hδ_pos
        let c : ℝ := y - x₀
        have hc_le : |c| ≤ (1 / 2 : ℝ) ^ (n + 2) / (1 + M) := by
          have h1 : |y - x₀| < (1 / 2 : ℝ) ^ (n + 2) / (1 + M) := by
            rw [← Real.dist_eq, dist_comm]
            exact lt_of_lt_of_le hy_dist (min_le_right _ _)
          exact le_of_lt h1
        let h' : ℝ → ℝ := fun t => s.h t + c * ρ (s.h t)
        have h'_sm : ContDiff ℝ ∞ h' :=
          s.hsm.add (contDiff_const.mul ((ρ.contDiff (n := (⊤ : ℕ∞))).comp s.hsm))
        have hstep_bd : ∀ k ≤ n + 1, ∀ t,
            dist (iteratedDeriv k h' t) (iteratedDeriv k s.h t) ≤ (1 / 2 : ℝ) ^ (n + 2) := by
          intro k hk t
          have hadd := iteratedDeriv_add_const_mul s.hsm ((ρ.contDiff (n := (⊤ : ℕ∞))).comp s.hsm) c k t
          change dist (iteratedDeriv k (fun z => s.h z + c * (ρ ∘ s.h) z) t)
              (iteratedDeriv k s.h t) ≤ (1 / 2 : ℝ) ^ (n + 2)
          rw [hadd, dist_eq_norm, add_sub_cancel_left, norm_mul, Real.norm_eq_abs]
          calc |c| * ‖iteratedDeriv k (ρ ∘ s.h) t‖
              ≤ ((1 / 2 : ℝ) ^ (n + 2) / (1 + M)) * M :=
                mul_le_mul hc_le (hM k hk t) (norm_nonneg _) (by positivity)
            _ ≤ (1 / 2 : ℝ) ^ (n + 2) := by
                have hpos : 0 < 1 + M := by linarith
                rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
                have hp : 0 ≤ (1 / 2 : ℝ) ^ (n + 2) := by positivity
                nlinarith
        have hfix : ∀ a ∈ s.F, h' a = s.h a := by
          intro a ha
          have hd : r / 2 ≤ dist (s.h a) x₀ := by
            have := hr_sep (s.h a) (Finset.mem_image_of_mem s.h ha)
            linarith
          have hz : ρ (s.h a) = 0 := ρ.zero_of_le_dist hd
          simp [h', hz]
        have hat_astar : h' astar = y := by
          have h1 : ρ (s.h astar) = 1 := by
            simpa [x₀] using ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
          simp [h', c, x₀, h1]
        have hderiv' : ∀ t, (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (n + 2) ≤ deriv h' t := by
          intro t
          have h1 := hstep_bd 1 (by omega) t
          rw [iteratedDeriv_one, iteratedDeriv_one, Real.dist_eq] at h1
          have h2 := (abs_le.mp h1).1
          have hhalf : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) := by
            rw [pow_succ]; ring
          linarith [s.hderiv t]
        refine ⟨⟨h', insert astar s.F, h'_sm, hderiv', ?_, ?_⟩,
          Finset.subset_insert _ _, hfix, hstep_bd,
          fun _ => Finset.mem_insert_self _ _,
          fun hodd => absurd heven (Nat.not_even_iff_odd.mpr hodd)⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | haF
          · exact (aEnum (n / 2)).2
          · exact s.hFA a haF
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | haF
          · rw [hat_astar]; exact hyB
          · rw [hfix a haF]; exact s.hFB a haF
    · -- Odd step: match bstar = (bEnum (n / 2) : ℝ)
      let bstar : ℝ := (bEnum (n / 2) : ℝ)
      by_cases hmem : bstar ∈ s.F.image s.h
      · rcases Finset.mem_image.mp hmem with ⟨a, haF, hab⟩
        refine ⟨⟨s.h, s.F, s.hsm, fun x => ?_, s.hFA, s.hFB⟩,
          Subset.rfl, fun _ _ => rfl, fun _ _ _ => by simp,
          fun hev => absurd hev heven, fun _ => ⟨a, haF, hab⟩⟩
        have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [s.hderiv x]
      · have hr_ex : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ s.F.image s.h, r ≤ dist y bstar := by
          by_cases hneF : (s.F.image s.h).Nonempty
          · let r := (s.F.image s.h).inf' hneF (fun y => dist y bstar)
            have hr_pos : 0 < r := by
              rw [Finset.lt_inf'_iff]
              intro y hy
              exact dist_pos.mpr fun heq => hmem (heq ▸ hy)
            exact ⟨r, hr_pos, fun y hy => Finset.inf'_le (fun z => dist z bstar) hy⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hneF
            exact ⟨1, zero_lt_one, by simp [hneF]⟩
        rcases hr_ex with ⟨r, hr_pos, hr_sep⟩
        let ρ : ContDiffBump bstar := ⟨r / 4, r / 2, by linarith, by linarith⟩
        obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedDeriv_comp (ρ.contDiff (n := (⊤ : ℕ∞)))
          ρ.hasCompactSupport s.hsm hderiv_half (n + 1)
        let δ : ℝ := min (r / 4) ((1 / 2 : ℝ) ^ (n + 2) / (1 + M))
        have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by positivity) (by linarith))
        obtain ⟨hinv, _, hright, _⟩ := contDiff_inv_of_deriv_ge_half s.hsm hderiv_half
        have hdense_img : Dense (s.h '' A) := by
          intro z
          have hmem_cl : hinv z ∈ closure A := hAd (hinv z)
          exact image_closure_subset_closure_image s.hsm.continuous ⟨hinv z, hmem_cl, hright z⟩
        obtain ⟨w, ⟨a, haA, rfl⟩, ha_dist⟩ := Metric.mem_closure_iff.mp (hdense_img bstar) δ hδ_pos
        let c : ℝ := bstar - s.h a
        have hc_le : |c| ≤ (1 / 2 : ℝ) ^ (n + 2) / (1 + M) := by
          have h1 : |bstar - s.h a| < (1 / 2 : ℝ) ^ (n + 2) / (1 + M) := by
            rw [← Real.dist_eq]
            exact lt_of_lt_of_le ha_dist (min_le_right _ _)
          exact le_of_lt h1
        have ha_in_rIn : s.h a ∈ Metric.closedBall bstar ρ.rIn := by
          rw [Metric.mem_closedBall, dist_comm]
          exact le_of_lt (lt_of_lt_of_le ha_dist (min_le_left _ _))
        let h' : ℝ → ℝ := fun t => s.h t + c * ρ (s.h t)
        have h'_sm : ContDiff ℝ ∞ h' :=
          s.hsm.add (contDiff_const.mul ((ρ.contDiff (n := (⊤ : ℕ∞))).comp s.hsm))
        have hstep_bd : ∀ k ≤ n + 1, ∀ t,
            dist (iteratedDeriv k h' t) (iteratedDeriv k s.h t) ≤ (1 / 2 : ℝ) ^ (n + 2) := by
          intro k hk t
          have hadd := iteratedDeriv_add_const_mul s.hsm ((ρ.contDiff (n := (⊤ : ℕ∞))).comp s.hsm) c k t
          change dist (iteratedDeriv k (fun z => s.h z + c * (ρ ∘ s.h) z) t)
              (iteratedDeriv k s.h t) ≤ (1 / 2 : ℝ) ^ (n + 2)
          rw [hadd, dist_eq_norm, add_sub_cancel_left, norm_mul, Real.norm_eq_abs]
          calc |c| * ‖iteratedDeriv k (ρ ∘ s.h) t‖
              ≤ ((1 / 2 : ℝ) ^ (n + 2) / (1 + M)) * M :=
                mul_le_mul hc_le (hM k hk t) (norm_nonneg _) (by positivity)
            _ ≤ (1 / 2 : ℝ) ^ (n + 2) := by
                have hpos : 0 < 1 + M := by linarith
                rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
                have hp : 0 ≤ (1 / 2 : ℝ) ^ (n + 2) := by positivity
                nlinarith
        have hfix : ∀ p ∈ s.F, h' p = s.h p := by
          intro p hp
          have hd : r / 2 ≤ dist (s.h p) bstar := by
            have := hr_sep (s.h p) (Finset.mem_image_of_mem s.h hp)
            linarith
          have hz : ρ (s.h p) = 0 := ρ.zero_of_le_dist hd
          simp [h', hz]
        have hat_a : h' a = bstar := by
          have h1 : ρ (s.h a) = 1 := ρ.one_of_mem_closedBall ha_in_rIn
          simp [h', c, h1]
        have hderiv' : ∀ t, (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (n + 2) ≤ deriv h' t := by
          intro t
          have h1 := hstep_bd 1 (by omega) t
          rw [iteratedDeriv_one, iteratedDeriv_one, Real.dist_eq] at h1
          have h2 := (abs_le.mp h1).1
          have hhalf : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) := by
            rw [pow_succ]; ring
          linarith [s.hderiv t]
        refine ⟨⟨h', insert a s.F, h'_sm, hderiv', ?_, ?_⟩,
          Finset.subset_insert _ _, hfix, hstep_bd,
          fun hev => absurd hev heven,
          fun _ => ⟨a, Finset.mem_insert_self _ _, hat_a⟩⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpF
          · exact haA
          · exact s.hFA p hpF
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpF
          · rw [hat_a]; exact (bEnum (n / 2)).2
          · rw [hfix p hpF]; exact s.hFB p hpF
  let s0 : CantorState A B 0 :=
    ⟨id, ∅, contDiff_id, fun x => by simp; norm_num, by simp, by simp⟩
  let next : ∀ n, CantorState A B n → CantorState A B (n + 1) :=
    fun n s => Classical.choose (hstep_exists n s)
  let next_spec : ∀ n (s : CantorState A B n),
      s.F ⊆ (next n s).F ∧
      (∀ a ∈ s.F, (next n s).h a = s.h a) ∧
      (∀ k ≤ n + 1, ∀ x, dist (iteratedDeriv k (next n s).h x) (iteratedDeriv k s.h x) ≤
        (1 / 2 : ℝ) ^ (n + 2)) ∧
      (Even n → (aEnum (n / 2) : ℝ) ∈ (next n s).F) ∧
      (Odd n → ∃ a ∈ (next n s).F, (next n s).h a = (bEnum (n / 2) : ℝ)) :=
    fun n s => Classical.choose_spec (hstep_exists n s)
  let seq : ∀ n, CantorState A B n := fun n => Nat.rec s0 next n
  have hF_mono : ∀ {m n}, m ≤ n → (seq m).F ⊆ (seq n).F := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step k hmk ih => exact Subset.trans ih (next_spec k (seq k)).1
  have hh_const : ∀ {m n}, m ≤ n → ∀ a ∈ (seq m).F, (seq n).h a = (seq m).h a := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro a ha
      rw [(next_spec k (seq k)).2.1 a (hF_mono hmk ha)]
      exact ih a ha
  obtain ⟨H, hH_sm, hH_tend, hH_deriv_tend⟩ := contDiff_of_uniform_iteratedDeriv
    (fun n => (seq n).h) (fun n => (seq n).hsm)
    (fun k n hkn x => (next_spec n (seq n)).2.2.1 k hkn x)
  have hH_deriv_ge : ∀ x, (1 / 2 : ℝ) ≤ deriv H x := by
    intro x
    refine ge_of_tendsto (hH_deriv_tend x) (Eventually.of_forall fun n => ?_)
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
    linarith [(seq n).hderiv x]
  obtain ⟨Hinv, hleft, hright, hinv_sm⟩ := contDiff_inv_of_deriv_ge_half hH_sm hH_deriv_ge
  have hH_at_F : ∀ n a, a ∈ (seq n).F → H a = (seq n).h a := by
    intro n a ha
    refine tendsto_nhds_unique (hH_tend a) ?_
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun m hnm => (hh_const hnm a ha).symm⟩)
  refine ⟨H, Hinv, hleft, hright, hH_sm, hinv_sm, ?_⟩
  intro x
  constructor
  · intro hxA
    obtain ⟨k, hk⟩ := haSurj ⟨x, hxA⟩
    have hx_eq : x = (aEnum k : ℝ) := congrArg Subtype.val hk.symm
    have hmem : (aEnum k : ℝ) ∈ (seq (2 * k + 1)).F := by
      have h1 := (next_spec (2 * k) (seq (2 * k))).2.2.2.1 ⟨k, by omega⟩
      simpa [Nat.mul_div_cancel_left k (by decide : 0 < 2)] using h1
    rw [hx_eq, hH_at_F (2 * k + 1) _ hmem]
    exact (seq (2 * k + 1)).hFB _ hmem
  · intro hxB
    obtain ⟨k, hk⟩ := hbSurj ⟨H x, hxB⟩
    have hHx_eq : H x = (bEnum k : ℝ) := congrArg Subtype.val hk.symm
    have h1 := (next_spec (2 * k + 1) (seq (2 * k + 1))).2.2.2.2 ⟨k, rfl⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv] at h1
    rcases h1 with ⟨a, haF, ha_eq⟩
    have hHa : H a = (bEnum k : ℝ) := by
      rw [hH_at_F (2 * k + 2) a haF, ha_eq]
    have hax : a = x := by
      have : H a = H x := hHa.trans hHx_eq.symm
      simpa [hleft] using congrArg Hinv this
    rw [← hax]
    exact (seq (2 * k + 2)).hFA a haF

/-- Base diffeomorphism `φ : I ≃ J` mapping `I ∩ ℚ` bijectively onto `J ∩ ℚ`. -/
lemma base_diffeo {I J : Set ℝ} (hI : IsOpenInterval I) (hJ : IsOpenInterval J) :
    ∃ (φ ψ : ℝ → ℝ),
      MapsTo φ I J ∧ MapsTo ψ J I ∧
      (∀ t ∈ I, ψ (φ t) = t) ∧ (∀ t ∈ J, φ (ψ t) = t) ∧
      ContDiffOn ℝ ∞ φ I ∧ ContDiffOn ℝ ∞ ψ J ∧
      (∀ t ∈ I, t ∈ Set.range qR ↔ φ t ∈ Set.range qR) := by
  obtain ⟨αI, βI, _, hβI_maps, hβαI, hαβI, hαI_sm, hβI_sm⟩ := openInterval_diffeo_univ hI
  obtain ⟨αJ, βJ, _, hβJ_maps, hβαJ, hαβJ, hαJ_sm, hβJ_sm⟩ := openInterval_diffeo_univ hJ
  let A : Set ℝ := αI '' (I ∩ Set.range qR)
  let B : Set ℝ := αJ '' (J ∩ Set.range qR)
  have hAc : A.Countable := ((Set.countable_range qR).mono Set.inter_subset_right).image αI
  have hBc : B.Countable := ((Set.countable_range qR).mono Set.inter_subset_right).image αJ
  have hAd : Dense A := by
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcont : ContinuousAt αI (βI y) :=
      (hαI_sm.continuousOn.continuousAt (hI.1.mem_nhds (hβI_maps (mem_univ y))))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI.1 (βI y) (hβI_maps (mem_univ y))
    obtain ⟨q, hq_mem, hq_dist⟩ :=
      Metric.mem_closure_iff.mp (dense_range_qR (βI y)) (min δ r) (lt_min hδ_pos hr_pos)
    have hq_ball : q ∈ Metric.ball (βI y) r := by
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_lt_of_le hq_dist (min_le_right _ _)
    refine ⟨αI q, ⟨q, ⟨hr_sub hq_ball, hq_mem⟩, rfl⟩, ?_⟩
    rw [← hαβI y, dist_comm]
    exact hδ (lt_of_lt_of_le (by rwa [dist_comm]) (min_le_left _ _))
  have hBd : Dense B := by
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcont : ContinuousAt αJ (βJ y) :=
      (hαJ_sm.continuousOn.continuousAt (hJ.1.mem_nhds (hβJ_maps (mem_univ y))))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hJ.1 (βJ y) (hβJ_maps (mem_univ y))
    obtain ⟨q, hq_mem, hq_dist⟩ :=
      Metric.mem_closure_iff.mp (dense_range_qR (βJ y)) (min δ r) (lt_min hδ_pos hr_pos)
    have hq_ball : q ∈ Metric.ball (βJ y) r := by
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_lt_of_le hq_dist (min_le_right _ _)
    refine ⟨αJ q, ⟨q, ⟨hr_sub hq_ball, hq_mem⟩, rfl⟩, ?_⟩
    rw [← hαβJ y, dist_comm]
    exact hδ (lt_of_lt_of_le (by rwa [dist_comm]) (min_le_left _ _))
  obtain ⟨H, Hinv, hHleft, hHright, hH_sm, hHinv_sm, hHAB⟩ := smooth_cantor_diffeo hAc hAd hBc hBd
  let φ : ℝ → ℝ := fun x => βJ (H (αI x))
  let ψ : ℝ → ℝ := fun y => βI (Hinv (αJ y))
  refine ⟨φ, ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _; exact hβJ_maps (mem_univ _)
  · intro y _; exact hβI_maps (mem_univ _)
  · intro x hx; simp [φ, ψ, hαβJ, hHleft, hβαI x hx]
  · intro y hy; simp [φ, ψ, hαβI, hHright, hβαJ y hy]
  · exact (hβJ_sm.comp hH_sm).comp_contDiffOn hαI_sm
  · exact (hβI_sm.comp hHinv_sm).comp_contDiffOn hαJ_sm
  · intro t ht
    have ht_A : t ∈ Set.range qR ↔ αI t ∈ A := by
      constructor
      · intro hq; exact ⟨t, ⟨ht, hq⟩, rfl⟩
      · rintro ⟨u, ⟨huI, huq⟩, hu_eq⟩
        have : u = t := by rw [← hβαI u huI, hu_eq, hβαI t ht]
        rwa [← this]
    have hφt_B : φ t ∈ Set.range qR ↔ H (αI t) ∈ B := by
      constructor
      · intro hq
        refine ⟨φ t, ⟨hβJ_maps (mem_univ _), hq⟩, ?_⟩
        simp [φ, hαβJ]
      · rintro ⟨v, ⟨hvJ, hvq⟩, hv_eq⟩
        have : v = φ t := by rw [← hβαJ v hvJ, hv_eq]
        rwa [← this]
    rw [ht_A, hφt_B]
    exact hHAB (αI t)

/-! ### Section 4: Explicit zero-ODE 1D and 2D local vertical diffeomorphisms -/

lemma intervalIntegral_eq_zero_of_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.uIcc a b, f t = 0) : ∫ t in a..b, f t = 0 := by
  have heq : Set.EqOn f (fun _ => (0 : ℝ)) (Set.uIcc a b) := fun t ht => hf t ht
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

/-- Integral lower bound for a `ContDiffBump` on `[c - rOut, c + rOut]`. -/
lemma bump_integral_ge {c : ℝ} (β : ContDiffBump c) :
    2 * β.rIn ≤ ∫ t in (c - β.rOut)..(c + β.rOut), β t := by
  have hc : Continuous β := (β.contDiff (n := (⊤ : ℕ∞))).continuous
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (c - β.rOut) (c - β.rIn))
    (hc.intervalIntegrable (μ := volume) (c - β.rIn) (c + β.rIn))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (c - β.rOut) (c + β.rIn))
    (hc.intervalIntegrable (μ := volume) (c + β.rIn) (c + β.rOut))
  rw [← h2, ← h1]
  have hL : 0 ≤ ∫ t in (c - β.rOut)..(c - β.rIn), β t :=
    intervalIntegral.integral_nonneg (by linarith [β.rIn_lt_rOut]) (fun t _ => β.nonneg)
  have hR : 0 ≤ ∫ t in (c + β.rIn)..(c + β.rOut), β t :=
    intervalIntegral.integral_nonneg (by linarith [β.rIn_lt_rOut]) (fun t _ => β.nonneg)
  have hM : ∫ t in (c - β.rIn)..(c + β.rIn), β t = 2 * β.rIn := by
    have heq : Set.EqOn (fun t => β t) (fun _ => (1 : ℝ)) (Set.uIcc (c - β.rIn) (c + β.rIn)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith [β.rIn_pos])] at ht
      exact β.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [ht.1, ht.2])
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

/-- Integral of a `ContDiffBump` over `[a, b]` containing `[c - rOut, c + rOut]` equals the integral
over `[c - rOut, c + rOut]`. -/
lemma bump_integral_eq {c a b : ℝ} (β : ContDiffBump c)
    (ha : a ≤ c - β.rOut) (hb : c + β.rOut ≤ b) :
    ∫ t in a..b, β t = ∫ t in (c - β.rOut)..(c + β.rOut), β t := by
  have hc : Continuous β := (β.contDiff (n := (⊤ : ℕ∞))).continuous
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a (c - β.rOut))
    (hc.intervalIntegrable (μ := volume) (c - β.rOut) (c + β.rOut))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a (c + β.rOut))
    (hc.intervalIntegrable (μ := volume) (c + β.rOut) b)
  rw [← h2, ← h1]
  have hL : ∫ t in a..(c - β.rOut), β t = 0 := by
    refine intervalIntegral_eq_zero_of_eq_zero fun t ht => ?_
    rw [Set.uIcc_of_le ha] at ht
    exact β.zero_of_le_dist (by rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2, β.rOut_pos])]; linarith [ht.2])
  have hR : ∫ t in (c + β.rOut)..b, β t = 0 := by
    refine intervalIntegral_eq_zero_of_eq_zero fun t ht => ?_
    rw [Set.uIcc_of_le hb] at ht
    exact β.zero_of_le_dist (by rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1, β.rOut_pos])]; linarith [ht.1])
  linarith

/-- Smooth 1D diffeomorphism `θ : ℝ ≃ ℝ` fixing `ℝ \ (min j m - 1/3, max j m + 1/3)`,
satisfying `θ j = m` and `deriv θ y ≥ c > 0` everywhere. -/
lemma bump1D (j m : ℕ) :
    ∃ (θ : ℝ → ℝ) (c : ℝ),
      0 < c ∧ ContDiff ℝ ∞ θ ∧ (∀ y, c ≤ deriv θ y) ∧
      θ (j : ℝ) = (m : ℝ) ∧
      (∀ y, y ≤ min (j : ℝ) (m : ℝ) - 1 / 3 ∨ max (j : ℝ) (m : ℝ) + 1 / 3 ≤ y → θ y = y) := by
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · -- Case j < m
    let a : ℝ := (j : ℝ) - 1 / 3
    let b : ℝ := (m : ℝ) + 1 / 3
    let Δ : ℝ := (m : ℝ) - (j : ℝ)
    have hΔ : 1 ≤ Δ := by
      have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    let β1 : ContDiffBump ((j : ℝ) - 1 / 6) := ⟨1 / 24, 1 / 12, by norm_num, by norm_num⟩
    let β2 : ContDiffBump (((j : ℝ) + b) / 2) :=
      ⟨(Δ + 1 / 3) / 2 - 1 / 12, (Δ + 1 / 3) / 2 - 1 / 24, by linarith, by linarith⟩
    let I1 : ℝ := ∫ t in (((j : ℝ) - 1 / 6) - β1.rOut)..(((j : ℝ) - 1 / 6) + β1.rOut), β1 t
    let I2 : ℝ := ∫ t in ((((j : ℝ) + b) / 2) - β2.rOut)..((((j : ℝ) + b) / 2) + β2.rOut), β2 t
    have hI1_ge : 1 / 12 ≤ I1 := by
      have := bump_integral_ge β1; norm_num [β1] at this; exact this
    have hI1_pos : 0 < I1 := by linarith
    have hI2_ge : Δ + 1 / 6 ≤ I2 := by
      have := bump_integral_ge β2
      dsimp [β2, I2] at this ⊢
      linarith
    have hI2_pos : 0 < I2 := by linarith
    let w : ℝ → ℝ := fun t => 1 + (Δ / I1) * β1 t - (Δ / I2) * β2 t
    have hw_sm : ContDiff ℝ ∞ w :=
      (contDiff_const.add (contDiff_const.mul (β1.contDiff (n := (⊤ : ℕ∞))))).sub
        (contDiff_const.mul (β2.contDiff (n := (⊤ : ℕ∞))))
    let c : ℝ := 1 - Δ / I2
    have hc_pos : 0 < c := by
      dsimp [c]
      have : Δ / I2 < 1 := (div_lt_one hI2_pos).mpr (by linarith)
      linarith
    have hw_ge : ∀ t, c ≤ w t := by
      intro t
      have h1 : 0 ≤ (Δ / I1) * β1 t := mul_nonneg (div_nonneg (by linarith) hI1_pos.le) β1.nonneg
      have h2 : (Δ / I2) * β2 t ≤ Δ / I2 := by
        calc (Δ / I2) * β2 t ≤ (Δ / I2) * 1 :=
              mul_le_mul_of_nonneg_left β2.le_one (div_nonneg (by linarith) hI2_pos.le)
          _ = Δ / I2 := mul_one _
      dsimp [w, c]; linarith
    have hβ1_zero_out : ∀ t, t ≤ a ∨ (j : ℝ) ≤ t → β1 t = 0 := by
      intro t ht
      refine β1.zero_of_le_dist ?_
      rw [Real.dist_eq]
      rcases ht with hta | htj
      · rw [abs_of_nonpos (by dsimp [a] at hta; linarith)]; dsimp [β1, a] at hta ⊢; linarith
      · rw [abs_of_nonneg (by linarith)]; dsimp [β1]; linarith
    have hβ2_zero_out : ∀ t, t ≤ (j : ℝ) ∨ b ≤ t → β2 t = 0 := by
      intro t ht
      refine β2.zero_of_le_dist ?_
      rw [Real.dist_eq]
      rcases ht with htj | htb
      · rw [abs_of_nonpos (by dsimp [b, Δ]; linarith)]; dsimp [β2, b, Δ]; linarith
      · rw [abs_of_nonneg (by dsimp [b, Δ] at htb ⊢; linarith)]; dsimp [β2, b, Δ] at htb ⊢; linarith
    have hw_one_out : ∀ t, t ≤ a ∨ b ≤ t → w t = 1 := by
      intro t ht
      rcases ht with hta | htb
      · have h1 := hβ1_zero_out t (Or.inl hta)
        have h2 := hβ2_zero_out t (Or.inl (by dsimp [a] at hta; linarith))
        simp [w, h1, h2]
      · have h1 := hβ1_zero_out t (Or.inr (by dsimp [b, Δ] at htb ⊢; linarith))
        have h2 := hβ2_zero_out t (Or.inr htb)
        simp [w, h1, h2]
    let θ : ℝ → ℝ := fun y => a + ∫ t in a..y, w t
    have hθ_hasDeriv : ∀ y, HasDerivAt θ (w y) y := fun y =>
      (intervalIntegral.integral_hasDerivAt_right
        (hw_sm.continuous.intervalIntegrable a y)
        (hw_sm.continuous.stronglyMeasurableAtFilter _ _)
        hw_sm.continuous.continuousAt).const_add a
    have hθ_deriv : deriv θ = w := by ext y; exact (hθ_hasDeriv y).deriv
    have hθ_sm : ContDiff ℝ ∞ θ :=
      contDiff_infty_iff_deriv.mpr ⟨fun y => (hθ_hasDeriv y).differentiableAt, hθ_deriv ▸ hw_sm⟩
    have hint_aj : ∫ t in a..(j : ℝ), w t = (m : ℝ) - a := by
      have hβ1_aj : ∫ t in a..(j : ℝ), β1 t = I1 :=
        bump_integral_eq β1 (by dsimp [a, β1]; linarith) (by dsimp [β1]; linarith)
      have hβ2_aj : ∫ t in a..(j : ℝ), β2 t = 0 := by
        refine intervalIntegral_eq_zero_of_eq_zero fun t ht => ?_
        rw [Set.uIcc_of_le (by dsimp [a]; linarith)] at ht
        exact hβ2_zero_out t (Or.inl ht.2)
      have hsplit : ∫ t in a..(j : ℝ), w t =
          (∫ t in a..(j : ℝ), (1 : ℝ)) + (Δ / I1) * (∫ t in a..(j : ℝ), β1 t) -
          (Δ / I2) * (∫ t in a..(j : ℝ), β2 t) := by
        have hi1 : IntervalIntegrable (fun _ => (1 : ℝ)) volume a (j : ℝ) := intervalIntegrable_const
        have hi2 : IntervalIntegrable (fun t => (Δ / I1) * β1 t) volume a (j : ℝ) :=
          (continuous_const.mul (β1.contDiff (n := (⊤ : ℕ∞))).continuous).intervalIntegrable _ _
        have hi3 : IntervalIntegrable (fun t => (Δ / I2) * β2 t) volume a (j : ℝ) :=
          (continuous_const.mul (β2.contDiff (n := (⊤ : ℕ∞))).continuous).intervalIntegrable _ _
        dsimp [w]
        rw [intervalIntegral.integral_sub (hi1.add hi2) hi3,
          intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hsplit, hβ1_aj, hβ2_aj, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        mul_zero, sub_zero, div_mul_cancel₀ _ hI1_pos.ne']
      dsimp [Δ]; ring
    have hint_jb : ∫ t in (j : ℝ)..b, w t = b - (m : ℝ) := by
      have hβ1_jb : ∫ t in (j : ℝ)..b, β1 t = 0 := by
        refine intervalIntegral_eq_zero_of_eq_zero fun t ht => ?_
        rw [Set.uIcc_of_le (by dsimp [b, Δ]; linarith)] at ht
        exact hβ1_zero_out t (Or.inr ht.1)
      have hβ2_jb : ∫ t in (j : ℝ)..b, β2 t = I2 :=
        bump_integral_eq β2 (by dsimp [b, Δ, β2]; linarith) (by dsimp [b, Δ, β2]; linarith)
      have hsplit : ∫ t in (j : ℝ)..b, w t =
          (∫ t in (j : ℝ)..b, (1 : ℝ)) + (Δ / I1) * (∫ t in (j : ℝ)..b, β1 t) -
          (Δ / I2) * (∫ t in (j : ℝ)..b, β2 t) := by
        have hi1 : IntervalIntegrable (fun _ => (1 : ℝ)) volume (j : ℝ) b := intervalIntegrable_const
        have hi2 : IntervalIntegrable (fun t => (Δ / I1) * β1 t) volume (j : ℝ) b :=
          (continuous_const.mul (β1.contDiff (n := (⊤ : ℕ∞))).continuous).intervalIntegrable _ _
        have hi3 : IntervalIntegrable (fun t => (Δ / I2) * β2 t) volume (j : ℝ) b :=
          (continuous_const.mul (β2.contDiff (n := (⊤ : ℕ∞))).continuous).intervalIntegrable _ _
        dsimp [w]
        rw [intervalIntegral.integral_sub (hi1.add hi2) hi3,
          intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hsplit, hβ1_jb, hβ2_jb, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        mul_zero, add_zero, div_mul_cancel₀ _ hI2_pos.ne']
      dsimp [Δ]; ring
    have hint_ab : ∫ t in a..b, w t = b - a := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hw_sm.continuous.intervalIntegrable a (j : ℝ))
        (hw_sm.continuous.intervalIntegrable (j : ℝ) b), hint_aj, hint_jb]
      ring
    refine ⟨θ, c, hc_pos, hθ_sm, fun y => by rw [hθ_deriv]; exact hw_ge y, ?_, ?_⟩
    · dsimp [θ]; rw [hint_aj]; ring
    · intro y hy
      have hmin : min (j : ℝ) (m : ℝ) = (j : ℝ) := min_eq_left (by exact_mod_cast hlt.le)
      have hmax : max (j : ℝ) (m : ℝ) = (m : ℝ) := max_eq_right (by exact_mod_cast hlt.le)
      rw [hmin, hmax] at hy
      rcases hy with hya | hyb
      · dsimp [θ]
        have heq : Set.EqOn w (fun _ => (1 : ℝ)) (Set.uIcc a y) := by
          intro t ht
          rw [Set.uIcc_of_ge hya] at ht
          exact hw_one_out t (Or.inl ht.2)
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
        ring
      · dsimp [θ]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hw_sm.continuous.intervalIntegrable a b)
          (hw_sm.continuous.intervalIntegrable b y), hint_ab]
        have heq : Set.EqOn w (fun _ => (1 : ℝ)) (Set.uIcc b y) := by
          intro t ht
          rw [Set.uIcc_of_le hyb] at ht
          exact hw_one_out t (Or.inr ht.1)
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
        ring
  · -- Case j = m
    exact ⟨id, 1, zero_lt_one, contDiff_id, fun _ => by simp, rfl, fun _ _ => rfl⟩
  · -- Case m < j (symmetric to j < m)
    let a : ℝ := (m : ℝ) - 1 / 3
    let b : ℝ := (j : ℝ) + 1 / 3
    let Δ : ℝ := (j : ℝ) - (m : ℝ)
    have hΔ : 1 ≤ Δ := by
      have : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
    let β1 : ContDiffBump ((a + (j : ℝ)) / 2) :=
      ⟨(Δ + 1 / 3) / 2 - 1 / 12, (Δ + 1 / 3) / 2 - 1 / 24, by linarith, by linarith⟩
    let β2 : ContDiffBump ((j : ℝ) + 1 / 6) := ⟨1 / 24, 1 / 12, by norm_num, by norm_num⟩
    let I1 : ℝ := ∫ t in (((a + (j : ℝ)) / 2) - β1.rOut)..(((a + (j : ℝ)) / 2) + β1.rOut), β1 t
    let I2 : ℝ := ∫ t in (((j : ℝ) + 1 / 6) - β2.rOut)..(((j : ℝ) + 1 / 6) + β2.rOut), β2 t
    have hI1_ge : Δ + 1 / 6 ≤ I1 := by
      have := bump_integral_ge β1
      dsimp [β1, I1] at this ⊢; linarith
    have hI1_pos : 0 < I1 := by linarith
    have hI2_ge : 1 / 12 ≤ I2 := by
      have := bump_integral_ge β2; norm_num [β2] at this; exact this
    have hI2_pos : 0 < I2 := by linarith
    let w : ℝ → ℝ := fun t => 1 - (Δ / I1) * β1 t + (Δ / I2) * β2 t
    have hw_sm : ContDiff ℝ ∞ w :=
      (contDiff_const.sub (contDiff_const.mul (β1.contDiff (n := (⊤ : ℕ∞))))).add
        (contDiff_const.mul (β2.contDiff (n := (⊤ : ℕ∞))))
    let c : ℝ := 1 - Δ / I1
    have hc_pos : 0 < c := by
      dsimp [c]
      have : Δ / I1 < 1 := (div_lt_one hI1_pos).mpr (by linarith)
      linarith
    have hw_ge : ∀ t, c ≤ w t := by
      intro t
      have h1 : (Δ / I1) * β1 t ≤ Δ / I1 := by
        calc (Δ / I1) * β1 t ≤ (Δ / I1) * 1 :=
              mul_le_mul_of_nonneg_left β1.le_one (div_nonneg (by linarith) hI1_pos.le)
          _ = Δ / I1 := mul_one _
      have h2 : 0 ≤ (Δ / I2) * β2 t := mul_nonneg (div_nonneg (by linarith) hI2_pos.le) β2.nonneg
      dsimp [w, c]; linarith
    have hβ1_zero_out : ∀ t, t ≤ a ∨ (j : ℝ) ≤ t → β1 t = 0 := by
      intro t ht
      refine β1.zero_of_le_dist ?_
      rw [Real.dist_eq]
      rcases ht with hta | htj
      · rw [abs_of_nonpos (by dsimp [a, Δ] at hta ⊢; linarith)]; dsimp [β1, a, Δ] at hta ⊢; linarith
      · rw [abs_of_nonneg (by dsimp [a, Δ]; linarith)]; dsimp [β1, a, Δ]; linarith
    have hβ2_zero_out : ∀ t, t ≤ (j : ℝ) ∨ b ≤ t → β2 t = 0 := by
      intro t ht
      refine β2.zero_of_le_dist ?_
      rw [Real.dist_eq]
      rcases ht with htj | htb
      · rw [abs_of_nonpos (by linarith)]; dsimp [β2]; linarith
      · rw [abs_of_nonneg (by dsimp [b] at htb; linarith)]; dsimp [β2, b] at htb ⊢; linarith
    have hw_one_out : ∀ t, t ≤ a ∨ b ≤ t → w t = 1 := by
      intro t ht
      rcases ht with hta | htb
      · have h1 := hβ1_zero_out t (Or.inl hta)
        have h2 := hβ2_zero_out t (Or.inl (by dsimp [a, Δ] at hta ⊢; linarith))
        simp [w, h1, h2]
      · have h1 := hβ1_zero_out t (Or.inr (by dsimp [b] at htb; linarith))
        have h2 := hβ2_zero_out t (Or.inr htb)
        simp [w, h1, h2]
    let θ : ℝ → ℝ := fun y => a + ∫ t in a..y, w t
    have hθ_hasDeriv : ∀ y, HasDerivAt θ (w y) y := fun y =>
      (intervalIntegral.integral_hasDerivAt_right
        (hw_sm.continuous.intervalIntegrable a y)
        (hw_sm.continuous.stronglyMeasurableAtFilter _ _)
        hw_sm.continuous.continuousAt).const_add a
    have hθ_deriv : deriv θ = w := by ext y; exact (hθ_hasDeriv y).deriv
    have hθ_sm : ContDiff ℝ ∞ θ :=
      contDiff_infty_iff_deriv.mpr ⟨fun y => (hθ_hasDeriv y).differentiableAt, hθ_deriv ▸ hw_sm⟩
    have hint_aj : ∫ t in a..(j : ℝ), w t = (m : ℝ) - a := by
      have hβ1_aj : ∫ t in a..(j : ℝ), β1 t = I1 :=
        bump_integral_eq β1 (by dsimp [a, Δ, β1]; linarith) (by dsimp [a, Δ, β1]; linarith)
      have hβ2_aj : ∫ t in a..(j : ℝ), β2 t = 0 := by
        refine intervalIntegral_eq_zero_of_eq_zero fun t ht => ?_
        rw [Set.uIcc_of_le (by dsimp [a, Δ]; linarith)] at ht
        exact hβ2_zero_out t (Or.inl ht.2)
      have hsplit : ∫ t in a..(j : ℝ), w t =
          (∫ t in a..(j : ℝ), (1 : ℝ)) - (Δ / I1) * (∫ t in a..(j : ℝ), β1 t) +
          (Δ / I2) * (∫ t in a..(j : ℝ), β2 t) := by
        have hi1 : IntervalIntegrable (fun _ => (1 : ℝ)) volume a (j : ℝ) := intervalIntegrable_const
        have hi2 : IntervalIntegrable (fun t => (Δ / I1) * β1 t) volume a (j : ℝ) :=
          (continuous_const.mul (β1.contDiff (n := (⊤ : ℕ∞))).continuous).intervalIntegrable _ _
        have hi3 : IntervalIntegrable (fun t => (Δ / I2) * β2 t) volume a (j : ℝ) :=
          (continuous_const.mul (β2.contDiff (n := (⊤ : ℕ∞))).continuous).intervalIntegrable _ _
        dsimp [w]
        rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
          intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hsplit, hβ1_aj, hβ2_aj, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        mul_zero, add_zero, div_mul_cancel₀ _ hI1_pos.ne']
      dsimp [Δ]; ring
    have hint_jb : ∫ t in (j : ℝ)..b, w t = b - (m : ℝ) := by
      have hβ1_jb : ∫ t in (j : ℝ)..b, β1 t = 0 := by
        refine intervalIntegral_eq_zero_of_eq_zero fun t ht => ?_
        rw [Set.uIcc_of_le (by dsimp [b]; linarith)] at ht
        exact hβ1_zero_out t (Or.inr ht.1)
      have hβ2_jb : ∫ t in (j : ℝ)..b, β2 t = I2 :=
        bump_integral_eq β2 (by dsimp [β2]; linarith) (by dsimp [b, β2]; linarith)
      have hsplit : ∫ t in (j : ℝ)..b, w t =
          (∫ t in (j : ℝ)..b, (1 : ℝ)) - (Δ / I1) * (∫ t in (j : ℝ)..b, β1 t) +
          (Δ / I2) * (∫ t in (j : ℝ)..b, β2 t) := by
        have hi1 : IntervalIntegrable (fun _ => (1 : ℝ)) volume (j : ℝ) b := intervalIntegrable_const
        have hi2 : IntervalIntegrable (fun t => (Δ / I1) * β1 t) volume (j : ℝ) b :=
          (continuous_const.mul (β1.contDiff (n := (⊤ : ℕ∞))).continuous).intervalIntegrable _ _
        have hi3 : IntervalIntegrable (fun t => (Δ / I2) * β2 t) volume (j : ℝ) b :=
          (continuous_const.mul (β2.contDiff (n := (⊤ : ℕ∞))).continuous).intervalIntegrable _ _
        dsimp [w]
        rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
          intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hsplit, hβ1_jb, hβ2_jb, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        mul_zero, sub_zero, div_mul_cancel₀ _ hI2_pos.ne']
      dsimp [Δ]; ring
    have hint_ab : ∫ t in a..b, w t = b - a := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hw_sm.continuous.intervalIntegrable a (j : ℝ))
        (hw_sm.continuous.intervalIntegrable (j : ℝ) b), hint_aj, hint_jb]
      ring
    refine ⟨θ, c, hc_pos, hθ_sm, fun y => by rw [hθ_deriv]; exact hw_ge y, ?_, ?_⟩
    · dsimp [θ]; rw [hint_aj]; ring
    · intro y hy
      have hmin : min (j : ℝ) (m : ℝ) = (m : ℝ) := min_eq_right (by exact_mod_cast hgt.le)
      have hmax : max (j : ℝ) (m : ℝ) = (j : ℝ) := max_eq_left (by exact_mod_cast hgt.le)
      rw [hmin, hmax] at hy
      rcases hy with hya | hyb
      · dsimp [θ]
        have heq : Set.EqOn w (fun _ => (1 : ℝ)) (Set.uIcc a y) := by
          intro t ht
          rw [Set.uIcc_of_ge hya] at ht
          exact hw_one_out t (Or.inl ht.2)
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
        ring
      · dsimp [θ]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hw_sm.continuous.intervalIntegrable a b)
          (hw_sm.continuous.intervalIntegrable b y), hint_ab]
        have heq : Set.EqOn w (fun _ => (1 : ℝ)) (Set.uIcc b y) := by
          intro t ht
          rw [Set.uIcc_of_le hyb] at ht
          exact hw_one_out t (Or.inr ht.1)
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- Explicit invertible lower-triangular linear map `(dx, dy) ↦ (dx, a*dx + b*dy)` on `ℝ × ℝ`. -/
noncomputable def lowerTriEquiv (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1, a * p.1 + b * p.2)
      invFun := fun p => (p.1, (p.2 - a * p.1) / b)
      map_add' := fun p q => by
        ext
        · simp
        · simp; ring
      map_smul' := fun r p => by
        ext
        · simp
        · simp; ring
      left_inv := fun p => by
        ext
        · rfl
        · simp [hb]
      right_inv := fun p => by
        ext
        · rfl
        · dsimp only; rw [mul_div_cancel₀ _ hb]; ring }

/-- Local vertical `C^∞` diffeomorphism on `ℝ × ℝ` supported inside the rectangle
`[x₀ - ε, x₀ + ε] × [min j m - 1/3, max j m + 1/3]` sending `(x₀, j) ↦ (x₀, m)` and fixing the
first coordinate. -/
lemma rectDiffeo (x₀ ε : ℝ) (hε : 0 < ε) (j m : ℕ) :
    ∃ (Ψ Ψinv : ℝ × ℝ → ℝ × ℝ),
      (∀ p, Ψinv (Ψ p) = p) ∧ (∀ p, Ψ (Ψinv p) = p) ∧
      ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψinv ∧
      (∀ p, (Ψ p).1 = p.1) ∧ (∀ p, (Ψinv p).1 = p.1) ∧
      Ψ (x₀, (j : ℝ)) = (x₀, (m : ℝ)) ∧
      (∀ p, p ∉ Set.Icc (x₀ - ε) (x₀ + ε) ×ˢ Set.Icc (min (j : ℝ) (m : ℝ) - 1 / 3)
          (max (j : ℝ) (m : ℝ) + 1 / 3) → Ψ p = p ∧ Ψinv p = p) := by
  obtain ⟨θ, c, hc_pos, hθ_sm, hθ_deriv, hθ_jm, hθ_out⟩ := bump1D j m
  let χ : ContDiffBump x₀ := ⟨ε / 2, ε, by linarith, by linarith⟩
  let g : ℝ → ℝ → ℝ := fun x y => (1 - χ x) * y + χ x * θ y
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, g p.1 p.2)
  have hΨ_sm : ContDiff ℝ ∞ Ψ := by
    refine contDiff_fst.prodMk ?_
    exact ((contDiff_const.sub ((χ.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst)).mul contDiff_snd).add
      (((χ.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst).mul (hθ_sm.comp contDiff_snd))
  have hg_deriv : ∀ x y, HasDerivAt (g x) ((1 - χ x) + χ x * deriv θ y) y := by
    intro x y
    have h1 : HasDerivAt (fun t => (1 - χ x) * t) ((1 - χ x) * 1) y :=
      (hasDerivAt_id y).const_mul (1 - χ x)
    have h2 : HasDerivAt (fun t => χ x * θ t) (χ x * deriv θ y) y :=
      ((hθ_sm.differentiable (by simp) y).hasDerivAt).const_mul (χ x)
    have h12 := h1.fun_add h2
    simpa [g, mul_one] using h12
  have hg_deriv_pos : ∀ x y, min 1 c ≤ (1 - χ x) + χ x * deriv θ y := by
    intro x y
    have hχ0 : 0 ≤ χ x := χ.nonneg
    have hχ1 : χ x ≤ 1 := χ.le_one
    have hθc : c ≤ deriv θ y := hθ_deriv y
    have h1 : (1 - χ x) * min 1 c ≤ 1 - χ x := by
      have : min 1 c ≤ 1 := min_le_left 1 c
      nlinarith
    have h2 : χ x * min 1 c ≤ χ x * deriv θ y := by
      have : min 1 c ≤ deriv θ y := le_trans (min_le_right 1 c) hθc
      nlinarith
    linarith
  have hmc_pos : 0 < min 1 c := lt_min zero_lt_one hc_pos
  have hg_bij : ∀ x, Function.Bijective (g x) := by
    intro x
    have hmono : StrictMono (g x) :=
      strictMono_of_deriv_pos fun y => by
        rw [(hg_deriv x y).deriv]; linarith [hg_deriv_pos x y]
    have hsurj : Function.Surjective (g x) := by
      intro z
      let a := min (j : ℝ) (m : ℝ) - 1 / 3
      let b := max (j : ℝ) (m : ℝ) + 1 / 3
      let lo := min a z
      let hi := max b z
      have hab : a ≤ b := by
        dsimp [a, b]
        have : min (j : ℝ) (m : ℝ) ≤ max (j : ℝ) (m : ℝ) :=
          le_trans (min_le_left _ _) (le_max_left _ _)
        linarith
      have hlo : g x lo ≤ z := by
        have h1 : lo ≤ a := min_le_left _ _
        have hθlo : θ lo = lo := hθ_out lo (Or.inl h1)
        have : g x lo = lo := by simp [g, hθlo]; ring
        rw [this]; exact min_le_right _ _
      have hhi : z ≤ g x hi := by
        have h1 : b ≤ hi := le_max_left _ _
        have hθhi : θ hi = hi := hθ_out hi (Or.inr h1)
        have : g x hi = hi := by simp [g, hθhi]; ring
        rw [this]; exact le_max_right _ _
      have hcont : Continuous (g x) :=
        (continuous_const.mul continuous_id).add (continuous_const.mul hθ_sm.continuous)
      obtain ⟨y, _, hy⟩ := intermediate_value_Icc
        (le_trans (min_le_left _ _) (le_trans hab (le_max_left _ _)))
        hcont.continuousOn ⟨hlo, hhi⟩
      exact ⟨y, hy⟩
    exact ⟨hmono.injective, hsurj⟩
  have hΨ_bij : Function.Bijective Ψ := by
    constructor
    · rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
      have hx : x1 = x2 := congrArg Prod.fst h
      subst hx
      have hy : g x1 y1 = g x1 y2 := congrArg Prod.snd h
      exact Prod.ext rfl ((hg_bij x1).1 hy)
    · rintro ⟨x, z⟩
      obtain ⟨y, hy⟩ := (hg_bij x).2 z
      exact ⟨(x, y), Prod.ext rfl hy⟩
  let Ψinv : ℝ × ℝ → ℝ × ℝ := Function.surjInv hΨ_bij.2
  have hright : ∀ p, Ψ (Ψinv p) = p := Function.surjInv_eq hΨ_bij.2
  have hleft : ∀ p, Ψinv (Ψ p) = p := fun p => hΨ_bij.1 (hright (Ψ p))
  have hΨinv_sm : ContDiff ℝ ∞ Ψinv := by
    rw [contDiff_iff_contDiffAt]
    intro q
    let p := Ψinv q
    have hpq : Ψ p = q := hright q
    let aVal : ℝ := (θ p.2 - p.2) * deriv χ p.1
    let bVal : ℝ := (1 - χ p.1) + χ p.1 * deriv θ p.2
    have hb_ne : bVal ≠ 0 := by linarith [hg_deriv_pos p.1 p.2]
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := lowerTriEquiv aVal bVal hb_ne
    have hfderiv : HasFDerivAt Ψ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
      have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        hasFDerivAt_fst
      have hsnd0 : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        hasFDerivAt_snd
      have hχd : HasFDerivAt (fun r : ℝ × ℝ => χ r.1)
          ((deriv χ p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        refine ((((χ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) p.1).hasDerivAt.hasFDerivAt).comp p hfst).congr_fderiv ?_
        ext <;> simp
      have hθd : HasFDerivAt (fun r : ℝ × ℝ => θ r.2)
          ((deriv θ p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        refine (((hθ_sm.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p hsnd0).congr_fderiv ?_
        ext <;> simp
      have hsub : HasFDerivAt (fun r : ℝ × ℝ => 1 - χ r.1)
          (-(deriv χ p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        ((hasFDerivAt_const (1 : ℝ) p).sub hχd).congr_fderiv (by ext <;> simp)
      have h1 : HasFDerivAt (fun r : ℝ × ℝ => (1 - χ r.1) * r.2)
          ((1 - χ p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            p.2 • (-(deriv χ p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
        (hsub.mul hsnd0).congr_fderiv (by ext <;> simp)
      have h2 : HasFDerivAt (fun r : ℝ × ℝ => χ r.1 * θ r.2)
          (χ p.1 • ((deriv θ p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            θ p.2 • ((deriv χ p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
        (hχd.mul hθd).congr_fderiv (by ext <;> simp)
      have hsnd : HasFDerivAt (fun r : ℝ × ℝ => g r.1 r.2)
          (aVal • ContinuousLinearMap.fst ℝ ℝ ℝ + bVal • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        refine (h1.add h2).congr_fderiv ?_
        ext
        · simp [aVal]; ring
        · simp [bVal]
      refine (hfst.prodMk hsnd).congr_fderiv ?_
      ext <;> simp [L, lowerTriEquiv]
    have hloc := hΨ_sm.contDiffAt.to_localInverse hfderiv (by simp)
    have hev : (hΨ_sm.contDiffAt.localInverse hfderiv (by simp)) =ᶠ[𝓝 (Ψ p)] Ψinv := by
      filter_upwards [(hΨ_sm.contDiffAt.hasStrictFDerivAt hfderiv (by simp)).eventually_right_inverse]
        with z hz
      apply hΨ_bij.1
      dsimp only [ContDiffAt.localInverse]
      rw [hz, hright]
    rw [← hpq]
    exact hloc.congr_of_eventuallyEq hev.symm
  have hΨ_out : ∀ p, p ∉ Set.Icc (x₀ - ε) (x₀ + ε) ×ˢ Set.Icc (min (j : ℝ) (m : ℝ) - 1 / 3)
      (max (j : ℝ) (m : ℝ) + 1 / 3) → Ψ p = p := by
    rintro ⟨x, y⟩ hp
    by_cases hx : x ∈ Set.Icc (x₀ - ε) (x₀ + ε)
    · have hy : y ∉ Set.Icc (min (j : ℝ) (m : ℝ) - 1 / 3) (max (j : ℝ) (m : ℝ) + 1 / 3) :=
        fun hy => hp ⟨hx, hy⟩
      have hor : y ≤ min (j : ℝ) (m : ℝ) - 1 / 3 ∨ max (j : ℝ) (m : ℝ) + 1 / 3 ≤ y := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
        exact hy.imp le_of_lt le_of_lt
      have hθy : θ y = y := hθ_out y hor
      exact Prod.ext rfl (by simp [Ψ, g, hθy]; ring)
    · have hd : ε ≤ dist x x₀ := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rw [Real.dist_eq]
        rcases hx with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hχ0 : χ x = 0 := χ.zero_of_le_dist hd
      exact Prod.ext rfl (by simp [Ψ, g, hχ0])
  refine ⟨Ψ, Ψinv, hleft, hright, hΨ_sm, hΨinv_sm,
    fun _ => rfl, fun p => by
      have h1 : (Ψ (Ψinv p)).1 = p.1 := congrArg Prod.fst (hright p)
      simpa [Ψ] using h1, ?_, ?_⟩
  · have hχ1 : χ x₀ = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    exact Prod.ext rfl (by simp [Ψ, g, hχ1, hθ_jm])
  · intro p hp
    have h1 := hΨ_out p hp
    refine ⟨h1, ?_⟩
    conv_lhs => rw [← h1]
    exact hleft p

/-! ### Section 5: Disjoint locally-finite gluing, `SlabIso`, and main theorem -/

/-- Global vertical `C^∞` diffeomorphism of `I × ℝ` sending `(qR j, j) ↦ (qR j, m j)` for every
`j` with `qR j ∈ I`. -/
lemma vertical_lift_diffeo {I J : Set ℝ} (hI : IsOpenInterval I)
    {φ ψ : ℝ → ℝ} (_hφ_maps : MapsTo φ I J) (_hψ_maps : MapsTo ψ J I)
    (hψφ : ∀ t ∈ I, ψ (φ t) = t) (_hφψ : ∀ t ∈ J, φ (ψ t) = t)
    (hφ_q : ∀ t ∈ I, t ∈ Set.range qR ↔ φ t ∈ Set.range qR) :
    ∃ (V Vinv : ℝ × ℝ → ℝ × ℝ),
      MapsTo V (I ×ˢ univ) (I ×ˢ univ) ∧
      MapsTo Vinv (I ×ˢ univ) (I ×ˢ univ) ∧
      (∀ p ∈ I ×ˢ univ, Vinv (V p) = p) ∧
      (∀ p ∈ I ×ˢ univ, V (Vinv p) = p) ∧
      ContDiffOn ℝ ∞ V (I ×ˢ univ) ∧
      ContDiffOn ℝ ∞ Vinv (I ×ˢ univ) ∧
      (∀ p ∈ I ×ˢ univ, (V p).1 = p.1) ∧
      (∀ p ∈ I ×ˢ univ, (Vinv p).1 = p.1) ∧
      (∀ p ∈ I ×ˢ univ, p ∈ K ↔ (φ p.1, (V p).2) ∈ K) := by
  let SI : Set ℕ := {j : ℕ | qR j ∈ I}
  have hm_ex : ∀ j : ℕ, ∃ m : ℕ, j ∈ SI → qR m = φ (qR j) := by
    intro j
    by_cases hj : j ∈ SI
    · obtain ⟨m, hm⟩ := (hφ_q (qR j) hj).mp ⟨j, rfl⟩
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose m hm_spec using hm_ex
  have hm_inj : Set.InjOn m SI := by
    intro j1 hj1 j2 hj2 heq
    have h1 : φ (qR j1) = φ (qR j2) := by rw [← hm_spec j1 hj1, ← hm_spec j2 hj2, heq]
    have h2 : qR j1 = qR j2 := by
      have := congrArg ψ h1
      rwa [hψφ (qR j1) hj1, hψφ (qR j2) hj2] at this
    exact qR_injective h2
  let Y : ℕ → Set ℝ := fun j =>
    Set.Icc (min (j : ℝ) (m j : ℝ) - 1 / 3) (max (j : ℝ) (m j : ℝ) + 1 / 3)
  have hfin_below : ∀ C : ℝ, {j ∈ SI | (Y j ∩ Set.Iic C).Nonempty}.Finite := by
    intro C
    obtain ⟨N, hN⟩ := exists_nat_gt (C + 1 / 3)
    have hsub : {j ∈ SI | (Y j ∩ Set.Iic C).Nonempty} ⊆
        {j : ℕ | j < N} ∪ (SI ∩ m ⁻¹' {k : ℕ | k < N}) := by
      intro j ⟨hjSI, ⟨y, hyY, hyC⟩⟩
      have hmin : min (j : ℝ) (m j : ℝ) < (N : ℝ) := by
        have : min (j : ℝ) (m j : ℝ) - 1 / 3 ≤ y := hyY.1
        have : y ≤ C := hyC
        linarith
      rcases lt_or_ge (j : ℝ) (m j : ℝ) with hlt | hge
      · left; exact_mod_cast (by rwa [min_eq_left hlt.le] at hmin : (j : ℝ) < (N : ℝ))
      · right; exact ⟨hjSI, by exact_mod_cast (by rwa [min_eq_right hge] at hmin : (m j : ℝ) < (N : ℝ))⟩
    have hfin1 : {j : ℕ | j < N}.Finite := Set.finite_lt_nat N
    have hfin2 : (SI ∩ m ⁻¹' {k : ℕ | k < N}).Finite := by
      refine Set.Finite.of_finite_image ?_ (hm_inj.mono Set.inter_subset_left)
      exact (Set.finite_lt_nat N).subset (by rintro _ ⟨j, ⟨_, hj⟩, rfl⟩; exact hj)
    exact (hfin1.union hfin2).subset hsub
  have hB_fin : ∀ j : ℕ, {ℓ ∈ SI | ℓ ≠ j ∧ (Y ℓ ∩ Y j).Nonempty}.Finite := by
    intro j
    refine (hfin_below (max (j : ℝ) (m j : ℝ) + 1 / 3)).subset ?_
    rintro ℓ ⟨hℓSI, _, ⟨y, hyℓ, hyj⟩⟩
    exact ⟨hℓSI, ⟨y, hyℓ, hyj.2⟩⟩
  have hε_ex : ∀ j : ℕ, ∃ ε : ℝ, 0 < ε ∧
      (j ∈ SI → Set.Icc (qR j - ε) (qR j + ε) ⊆ I ∧
        ∀ ℓ ∈ SI, ℓ ≠ j → (Y ℓ ∩ Y j).Nonempty → ε ≤ |qR j - qR ℓ| / 3) := by
    intro j
    by_cases hj : j ∈ SI
    · obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hI.1 (qR j) hj
      let Bf : Finset ℕ := (hB_fin j).toFinset
      by_cases hBne : Bf.Nonempty
      · let dmin := Bf.inf' hBne (fun ℓ => |qR j - qR ℓ| / 3)
        have hdmin_pos : 0 < dmin := by
          rw [Finset.lt_inf'_iff]
          intro ℓ hℓ
          have hne : ℓ ≠ j := ((hB_fin j).mem_toFinset.mp hℓ).2.1
          have hqne : qR j - qR ℓ ≠ 0 := sub_ne_zero.mpr fun h => hne (qR_injective h.symm)
          exact div_pos (abs_pos.mpr hqne) (by norm_num)
        refine ⟨min (δ / 2) dmin, lt_min (by linarith) hdmin_pos, fun _ => ⟨?_, ?_⟩⟩
        · intro x hx
          refine hδ_ball ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hle : min (δ / 2) dmin ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hx.1, hx.2]
        · intro ℓ hℓSI hne hY
          have hmem : ℓ ∈ Bf := (hB_fin j).mem_toFinset.mpr ⟨hℓSI, hne, hY⟩
          exact le_trans (min_le_right _ _) (Finset.inf'_le (fun r => |qR j - qR r| / 3) hmem)
      · rw [Finset.not_nonempty_iff_eq_empty] at hBne
        refine ⟨δ / 2, by linarith, fun _ => ⟨?_, ?_⟩⟩
        · intro x hx
          refine hδ_ball ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hx.1, hx.2]
        · intro ℓ hℓSI hne hY
          have hmem : ℓ ∈ Bf := (hB_fin j).mem_toFinset.mpr ⟨hℓSI, hne, hY⟩
          rw [hBne] at hmem; simp at hmem
    · exact ⟨1, zero_lt_one, fun h => absurd h hj⟩
  choose ε hε_pos hε_spec using hε_ex
  let R : ℕ → Set (ℝ × ℝ) := fun j => Set.Icc (qR j - ε j) (qR j + ε j) ×ˢ Y j
  have hR_closed : ∀ j, IsClosed (R j) := fun _ => isClosed_Icc.prod isClosed_Icc
  have hR_disj : ∀ j1 ∈ SI, ∀ j2 ∈ SI, j1 ≠ j2 → Disjoint (R j1) (R j2) := by
    intro j1 hj1 j2 hj2 hne
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    have hY12 : (Y j2 ∩ Y j1).Nonempty := ⟨y, hy2, hy1⟩
    have hY21 : (Y j1 ∩ Y j2).Nonempty := ⟨y, hy1, hy2⟩
    have h1 := (hε_spec j1 hj1).2 j2 hj2 hne.symm hY12
    have h2 := (hε_spec j2 hj2).2 j1 hj1 hne hY21
    have hqpos : 0 < |qR j1 - qR j2| := abs_pos.mpr (sub_ne_zero.mpr fun h => hne (qR_injective h))
    have hdist : |qR j1 - qR j2| ≤ ε j1 + ε j2 := by
      have hx1' : |x - qR j1| ≤ ε j1 := abs_le.mpr ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
      have hx2' : |x - qR j2| ≤ ε j2 := abs_le.mpr ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
      have htri : |qR j1 - qR j2| ≤ |x - qR j1| + |x - qR j2| := by
        have : qR j1 - qR j2 = -(x - qR j1) + (x - qR j2) := by ring
        rw [this]
        exact le_trans (abs_add_le _ _) (by rw [abs_neg])
      linarith
    rw [abs_sub_comm (qR j2) (qR j1)] at h2
    linarith
  have hR_mem_self : ∀ j ∈ SI, (qR j, (j : ℝ)) ∈ R j := by
    intro j _
    refine ⟨⟨by linarith [hε_pos j], by linarith [hε_pos j]⟩,
      ⟨by linarith [min_le_left (j : ℝ) (m j : ℝ)], by linarith [le_max_left (j : ℝ) (m j : ℝ)]⟩⟩
  have hloc_ex : ∀ j : ℕ, ∃ (Ψj Ψinvj : ℝ × ℝ → ℝ × ℝ),
      (∀ p, Ψinvj (Ψj p) = p) ∧ (∀ p, Ψj (Ψinvj p) = p) ∧
      ContDiff ℝ ∞ Ψj ∧ ContDiff ℝ ∞ Ψinvj ∧
      (∀ p, (Ψj p).1 = p.1) ∧ (∀ p, (Ψinvj p).1 = p.1) ∧
      Ψj (qR j, (j : ℝ)) = (qR j, (m j : ℝ)) ∧
      (∀ p, p ∉ R j → Ψj p = p ∧ Ψinvj p = p) :=
    fun j => rectDiffeo (qR j) (ε j) (hε_pos j) j (m j)
  choose Ψloc Ψinvloc hloc_left hloc_right hloc_sm hloc_inv_sm
    hloc_fst hloc_inv_fst hloc_jm hloc_out using hloc_ex
  have hloc_maps_R : ∀ j p, p ∈ R j → Ψloc j p ∈ R j := by
    intro j p hp
    by_contra hnot
    have h1 : Ψinvloc j (Ψloc j p) = Ψloc j p := (hloc_out j (Ψloc j p) hnot).2
    rw [hloc_left j p] at h1
    exact hnot (h1 ▸ hp)
  have hloc_inv_maps_R : ∀ j p, p ∈ R j → Ψinvloc j p ∈ R j := by
    intro j p hp
    by_contra hnot
    have h1 : Ψloc j (Ψinvloc j p) = Ψinvloc j p := (hloc_out j (Ψinvloc j p) hnot).1
    rw [hloc_right j p] at h1
    exact hnot (h1 ▸ hp)
  let V : ℝ × ℝ → ℝ × ℝ := fun p =>
    if h : ∃ j ∈ SI, p ∈ R j then Ψloc (Classical.choose h) p else p
  let Vinv : ℝ × ℝ → ℝ × ℝ := fun p =>
    if h : ∃ j ∈ SI, p ∈ R j then Ψinvloc (Classical.choose h) p else p
  have hV_on_R : ∀ j ∈ SI, ∀ p ∈ R j, V p = Ψloc j p := by
    intro j hj p hp
    have hex : ∃ k ∈ SI, p ∈ R k := ⟨j, hj, hp⟩
    dsimp only [V]
    rw [dite_eq_left hex]
    have hch := Classical.choose_spec hex
    have heq : Classical.choose hex = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hR_disj _ hch.1 j hj hne) hch.2 hp
    rw [heq]
  have hVinv_on_R : ∀ j ∈ SI, ∀ p ∈ R j, Vinv p = Ψinvloc j p := by
    intro j hj p hp
    have hex : ∃ k ∈ SI, p ∈ R k := ⟨j, hj, hp⟩
    dsimp only [Vinv]
    rw [dite_eq_left hex]
    have hch := Classical.choose_spec hex
    have heq : Classical.choose hex = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hR_disj _ hch.1 j hj hne) hch.2 hp
    rw [heq]
  have hV_off : ∀ p, (∀ j ∈ SI, p ∉ R j) → V p = p := by
    intro p hp
    have hnot : ¬ ∃ j ∈ SI, p ∈ R j := by rintro ⟨j, hj, hmem⟩; exact hp j hj hmem
    dsimp only [V]
    exact dite_eq_right hnot
  have hVinv_off : ∀ p, (∀ j ∈ SI, p ∉ R j) → Vinv p = p := by
    intro p hp
    have hnot : ¬ ∃ j ∈ SI, p ∈ R j := by rintro ⟨j, hj, hmem⟩; exact hp j hj hmem
    dsimp only [Vinv]
    exact dite_eq_right hnot
  have hV_fst : ∀ p, (V p).1 = p.1 := by
    intro p
    by_cases h : ∃ j ∈ SI, p ∈ R j
    · rcases h with ⟨j, hj, hp⟩
      rw [hV_on_R j hj p hp, hloc_fst]
    · push Not at h
      rw [hV_off p h]
  have hVinv_fst : ∀ p, (Vinv p).1 = p.1 := by
    intro p
    by_cases h : ∃ j ∈ SI, p ∈ R j
    · rcases h with ⟨j, hj, hp⟩
      rw [hVinv_on_R j hj p hp, hloc_inv_fst]
    · push Not at h
      rw [hVinv_off p h]
  have hV_left : ∀ p, Vinv (V p) = p := by
    intro p
    by_cases h : ∃ j ∈ SI, p ∈ R j
    · rcases h with ⟨j, hj, hp⟩
      rw [hV_on_R j hj p hp, hVinv_on_R j hj _ (hloc_maps_R j p hp), hloc_left]
    · push Not at h
      rw [hV_off p h, hVinv_off p h]
  have hV_right : ∀ p, V (Vinv p) = p := by
    intro p
    by_cases h : ∃ j ∈ SI, p ∈ R j
    · rcases h with ⟨j, hj, hp⟩
      rw [hVinv_on_R j hj p hp, hV_on_R j hj _ (hloc_inv_maps_R j p hp), hloc_right]
    · push Not at h
      rw [hVinv_off p h, hV_off p h]
  have hV_sm : ContDiffOn ℝ ∞ V (I ×ˢ univ) ∧ ContDiffOn ℝ ∞ Vinv (I ×ˢ univ) := by
    have hloc_eq : ∀ p₀ ∈ I ×ˢ univ,
        ∃ W : Set (ℝ × ℝ), IsOpen W ∧ p₀ ∈ W ∧
          ∃ (f1 f2 : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ f1 ∧ ContDiff ℝ ∞ f2 ∧
            Set.EqOn V f1 W ∧ Set.EqOn Vinv f2 W := by
      rintro ⟨x₀, y₀⟩ ⟨hx₀, _⟩
      let Sfin : Set ℕ := {j ∈ SI | (Y j ∩ Set.Iic (y₀ + 1)).Nonempty}
      have hSfin : Sfin.Finite := hfin_below (y₀ + 1)
      let strip : Set (ℝ × ℝ) := I ×ˢ Set.Iio (y₀ + 1)
      have hstrip_open : IsOpen strip := hI.1.prod isOpen_Iio
      have hp₀_strip : (x₀, y₀) ∈ strip := ⟨hx₀, by show y₀ < y₀ + 1; linarith⟩
      by_cases hhit : ∃ j₀ ∈ SI, (x₀, y₀) ∈ R j₀
      · rcases hhit with ⟨j₀, hj₀SI, hp₀R⟩
        let bad : Set (ℝ × ℝ) := ⋃ j ∈ hSfin.toFinset.erase j₀, R j
        have hbad_closed : IsClosed bad :=
          isClosed_biUnion_finset fun j _ => hR_closed j
        refine ⟨strip \ bad, hstrip_open.sdiff hbad_closed, ⟨hp₀_strip, ?_⟩,
          Ψloc j₀, Ψinvloc j₀, hloc_sm j₀, hloc_inv_sm j₀, ?_, ?_⟩
        · intro hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨j, hj_er, hp₀Rj⟩
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj_er).1
          have hjSI : j ∈ SI := (hSfin.mem_toFinset.mp (Finset.mem_erase.mp hj_er).2).1
          exact Set.disjoint_left.mp (hR_disj j hjSI j₀ hj₀SI hne) hp₀Rj hp₀R
        · intro p ⟨hp_strip, hp_notbad⟩
          by_cases hpR : p ∈ R j₀
          · exact hV_on_R j₀ hj₀SI p hpR
          · have hnone : ∀ j ∈ SI, p ∉ R j := by
              intro j hjSI hpRj
              by_cases hjeq : j = j₀
              · exact hpR (hjeq ▸ hpRj)
              · have hjS : j ∈ Sfin := ⟨hjSI, ⟨p.2, hpRj.2, le_of_lt hp_strip.2⟩⟩
                exact hp_notbad (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hjeq, hSfin.mem_toFinset.mpr hjS⟩) hpRj)
            rw [hV_off p hnone, (hloc_out j₀ p hpR).1]
        · intro p ⟨hp_strip, hp_notbad⟩
          by_cases hpR : p ∈ R j₀
          · exact hVinv_on_R j₀ hj₀SI p hpR
          · have hnone : ∀ j ∈ SI, p ∉ R j := by
              intro j hjSI hpRj
              by_cases hjeq : j = j₀
              · exact hpR (hjeq ▸ hpRj)
              · have hjS : j ∈ Sfin := ⟨hjSI, ⟨p.2, hpRj.2, le_of_lt hp_strip.2⟩⟩
                exact hp_notbad (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hjeq, hSfin.mem_toFinset.mpr hjS⟩) hpRj)
            rw [hVinv_off p hnone, (hloc_out j₀ p hpR).2]
      · push Not at hhit
        let bad : Set (ℝ × ℝ) := ⋃ j ∈ hSfin.toFinset, R j
        have hbad_closed : IsClosed bad :=
          isClosed_biUnion_finset fun j _ => hR_closed j
        refine ⟨strip \ bad, hstrip_open.sdiff hbad_closed, ⟨hp₀_strip, ?_⟩,
          id, id, contDiff_id, contDiff_id, ?_, ?_⟩
        · intro hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨j, hj_fin, hp₀Rj⟩
          exact hhit j (hSfin.mem_toFinset.mp hj_fin).1 hp₀Rj
        · intro p ⟨hp_strip, hp_notbad⟩
          refine hV_off p fun j hjSI hpRj => ?_
          have hjS : j ∈ Sfin := ⟨hjSI, ⟨p.2, hpRj.2, le_of_lt hp_strip.2⟩⟩
          exact hp_notbad (Set.mem_biUnion (hSfin.mem_toFinset.mpr hjS) hpRj)
        · intro p ⟨hp_strip, hp_notbad⟩
          refine hVinv_off p fun j hjSI hpRj => ?_
          have hjS : j ∈ Sfin := ⟨hjSI, ⟨p.2, hpRj.2, le_of_lt hp_strip.2⟩⟩
          exact hp_notbad (Set.mem_biUnion (hSfin.mem_toFinset.mpr hjS) hpRj)
    constructor
    · intro p₀ hp₀
      obtain ⟨W, hW_open, hp₀W, f1, _, hf1_sm, _, hEq1, _⟩ := hloc_eq p₀ hp₀
      exact (hf1_sm.contDiffAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hp₀W) hEq1)).contDiffWithinAt
    · intro p₀ hp₀
      obtain ⟨W, hW_open, hp₀W, _, f2, _, hf2_sm, _, hEq2⟩ := hloc_eq p₀ hp₀
      exact (hf2_sm.contDiffAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hp₀W) hEq2)).contDiffWithinAt
  have hK_iff : ∀ p ∈ I ×ˢ univ, p ∈ K ↔ (φ p.1, (V p).2) ∈ K := by
    rintro ⟨x, y⟩ ⟨hxI, _⟩
    constructor
    · rintro ⟨j, hj_eq⟩
      have hxj : x = qR j := congrArg Prod.fst hj_eq
      have hyj : y = (j : ℝ) := congrArg Prod.snd hj_eq
      subst hxj; subst hyj
      have hjSI : j ∈ SI := hxI
      have hVval : V (qR j, (j : ℝ)) = (qR j, (m j : ℝ)) := by
        rw [hV_on_R j hjSI _ (hR_mem_self j hjSI), hloc_jm j]
      refine ⟨m j, ?_⟩
      ext
      · exact (hm_spec j hjSI).symm
      · simp [hVval]
    · rintro ⟨k, hk_eq⟩
      have hφx : φ x = qR k := congrArg Prod.fst hk_eq
      have hVy : (V (x, y)).2 = (k : ℝ) := congrArg Prod.snd hk_eq
      obtain ⟨j, hjx⟩ := (hφ_q x hxI).mpr ⟨k, hφx.symm⟩
      have hx_eq : x = qR j := hjx.symm
      subst hx_eq
      have hjSI : j ∈ SI := hxI
      have hmk : m j = k := qR_injective ((hm_spec j hjSI).trans hφx)
      have hV_at_j : V (qR j, (j : ℝ)) = (qR j, (m j : ℝ)) := by
        rw [hV_on_R j hjSI _ (hR_mem_self j hjSI), hloc_jm j]
      have hV_eq : V (qR j, y) = V (qR j, (j : ℝ)) := by
        apply Prod.ext
        · rw [hV_fst, hV_fst]
        · rw [hVy, hV_at_j, hmk]
      have hy_eq : (qR j, y) = (qR j, (j : ℝ)) := by
        have h1 := congrArg Vinv hV_eq
        rw [hV_left, hV_left] at h1
        exact h1
      exact ⟨j, hy_eq⟩
  exact ⟨V, Vinv,
    fun p hp => ⟨by rw [hV_fst]; exact hp.1, trivial⟩,
    fun p hp => ⟨by rw [hVinv_fst]; exact hp.1, trivial⟩,
    fun p _ => hV_left p, fun p _ => hV_right p,
    hV_sm.1, hV_sm.2,
    fun p _ => hV_fst p, fun p _ => hVinv_fst p, hK_iff⟩

/-- Trivial action of the 1D Lie group `G = ℝˣ` on `M`. -/
@[instance_reducible]
def trivialActionM : MulAction ℝˣ M where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Any two open interval slabs of `fProj : M → ℝ` are `ℝˣ`-equivariantly diffeomorphic. -/
lemma slabIso_M (I J : Set ℝ) (hI : IsOpenInterval I) (hJ : IsOpenInterval J) :
    let _ : MulAction ℝˣ M := trivialActionM
    SlabIso (E := ℝ × ℝ) (G := ℝˣ) fProj I J := by
  let _ : MulAction ℝˣ M := trivialActionM
  obtain ⟨φ, ψ, hφ_maps, hψ_maps, hψφ, hφψ, hφ_sm, hψ_sm, hφ_q⟩ := base_diffeo hI hJ
  obtain ⟨V, Vinv, hV_maps, hVinv_maps, hV_left, hV_right, hV_sm, hVinv_sm,
    hV_fst, hVinv_fst, hK_iff⟩ := vertical_lift_diffeo hI hφ_maps hψ_maps hψφ hφψ hφ_q
  let Φraw : ℝ × ℝ → ℝ × ℝ := fun p => (φ p.1, (V p).2)
  let Ψraw : ℝ × ℝ → ℝ × ℝ := fun q => Vinv (ψ q.1, q.2)
  have hΦraw_maps : ∀ p ∈ I ×ˢ univ, Φraw p ∈ J ×ˢ univ :=
    fun p hp => ⟨hφ_maps hp.1, trivial⟩
  have hΨraw_maps : ∀ q ∈ J ×ˢ univ, Ψraw q ∈ I ×ˢ univ :=
    fun q hq => hVinv_maps ⟨hψ_maps hq.1, trivial⟩
  have hΨΦraw : ∀ p ∈ I ×ˢ univ, Ψraw (Φraw p) = p := by
    intro p hp
    dsimp [Φraw, Ψraw]
    rw [hψφ p.1 hp.1]
    have : (p.1, (V p).2) = V p := Prod.ext (hV_fst p hp).symm rfl
    rw [this, hV_left p hp]
  have hΦΨraw : ∀ q ∈ J ×ˢ univ, Φraw (Ψraw q) = q := by
    intro q hq
    dsimp [Φraw, Ψraw]
    have hq' : (ψ q.1, q.2) ∈ I ×ˢ univ := ⟨hψ_maps hq.1, trivial⟩
    have h1 : (Vinv (ψ q.1, q.2)).1 = ψ q.1 := hVinv_fst _ hq'
    have h2 : V (Vinv (ψ q.1, q.2)) = (ψ q.1, q.2) := hV_right _ hq'
    rw [h1, hφψ q.1 hq.1, h2]
  have hΦraw_notK : ∀ p ∈ I ×ˢ univ, p ∉ K → Φraw p ∉ K :=
    fun p hp hnot hK => hnot ((hK_iff p hp).mpr hK)
  have hΨraw_notK : ∀ q ∈ J ×ˢ univ, q ∉ K → Ψraw q ∉ K := by
    intro q hq hnot hK
    have hpI : Ψraw q ∈ I ×ˢ univ := hΨraw_maps q hq
    have h1 : Φraw (Ψraw q) ∈ K := (hK_iff (Ψraw q) hpI).mp hK
    rw [hΦΨraw q hq] at h1
    exact hnot h1
  let Φ : M → M := fun x =>
    if h : x.1.1 ∈ I then ⟨Φraw x.1, hΦraw_notK x.1 ⟨h, trivial⟩ x.2⟩ else basePt
  let Ψ : M → M := fun y =>
    if h : y.1.1 ∈ J then ⟨Ψraw y.1, hΨraw_notK y.1 ⟨h, trivial⟩ y.2⟩ else basePt
  have hΦ_val : ∀ x ∈ fProj ⁻¹' I, (Φ x).1 = Φraw x.1 := fun x hx => by
    have hx' : x.1.1 ∈ I := hx
    dsimp only [Φ]
    rw [dite_eq_left hx']
  have hΨ_val : ∀ y ∈ fProj ⁻¹' J, (Ψ y).1 = Ψraw y.1 := fun y hy => by
    have hy' : y.1.1 ∈ J := hy
    dsimp only [Ψ]
    rw [dite_eq_left hy']
  have hΦraw_sm : ContDiffOn ℝ ∞ Φraw (I ×ˢ univ) :=
    (hφ_sm.comp (contDiffOn_fst (s := I ×ˢ univ)) (fun p hp => hp.1)).prodMk
      ((contDiffOn_snd (s := I ×ˢ univ)).comp hV_sm hV_maps)
  have hΨraw_sm : ContDiffOn ℝ ∞ Ψraw (J ×ˢ univ) := by
    have hpair : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (ψ q.1, q.2)) (J ×ˢ univ) :=
      (hψ_sm.comp (contDiffOn_fst (s := J ×ˢ univ)) (fun q hq => hq.1)).prodMk
        (contDiffOn_snd (s := J ×ˢ univ))
    exact hVinv_sm.comp hpair (fun q hq => ⟨hψ_maps hq.1, trivial⟩)
  have hΦ_mdiff : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Φ (fProj ⁻¹' I) := by
    intro x hx
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    have hcomp : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Φraw ∘ Subtype.val) (fProj ⁻¹' I) x :=
      (hΦraw_sm.contMDiffOn _ ⟨hx, trivial⟩).comp x (contMDiff_subtype_val x).contMDiffWithinAt
        (fun z hz => ⟨hz, trivial⟩)
    exact hcomp.congr (fun z hz => hΦ_val z hz) (hΦ_val x hx)
  have hΨ_mdiff : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Ψ (fProj ⁻¹' J) := by
    intro y hy
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    have hcomp : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Ψraw ∘ Subtype.val) (fProj ⁻¹' J) y :=
      (hΨraw_sm.contMDiffOn _ ⟨hy, trivial⟩).comp y (contMDiff_subtype_val y).contMDiffWithinAt
        (fun z hz => ⟨hz, trivial⟩)
    exact hcomp.congr (fun z hz => hΨ_val z hz) (hΨ_val y hy)
  refine ⟨Φ, Ψ, φ, ψ, ?_, ?_, ?_, ?_, hΦ_mdiff, hΨ_mdiff, fun _ _ _ => rfl,
    hφ_maps, hψ_maps, hψφ, hφψ, hφ_sm, hψ_sm, ?_⟩
  · intro x hx
    change (Φ x).1.1 ∈ J
    rw [hΦ_val x hx]
    exact hφ_maps hx
  · intro y hy
    change (Ψ y).1.1 ∈ I
    rw [hΨ_val y hy]
    exact (hΨraw_maps y.1 ⟨hy, trivial⟩).1
  · intro x hx
    apply Subtype.ext
    have hΦmem : Φ x ∈ fProj ⁻¹' J := by
      change (Φ x).1.1 ∈ J
      rw [hΦ_val x hx]; exact hφ_maps hx
    rw [hΨ_val (Φ x) hΦmem, hΦ_val x hx, hΨΦraw x.1 ⟨hx, trivial⟩]
  · intro y hy
    apply Subtype.ext
    have hΨmem : Ψ y ∈ fProj ⁻¹' I := by
      change (Ψ y).1.1 ∈ I
      rw [hΨ_val y hy]; exact (hΨraw_maps y.1 ⟨hy, trivial⟩).1
    rw [hΦ_val (Ψ y) hΨmem, hΨ_val y hy, hΦΨraw y.1 ⟨hy, trivial⟩]
  · intro x hx
    change (Φ x).1.1 = φ x.1.1
    rw [hΦ_val x hx]

end Counterexample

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
  intro hall
  let _ : MulAction ℝˣ Counterexample.M := Counterexample.trivialActionM
  have : SecondCountableTopology ℝˣ :=
    (Units.isInducing_embedProduct (M := ℝ)).secondCountableTopology
  obtain ⟨Fl, hFl_sm, hFl0, hFl_add, hFl_f, _⟩ :=
    hall (ℝ × ℝ) Counterexample.M ℝ ℝˣ
      (by
        change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
          (Prod.snd : ℝˣ × Counterexample.M → Counterexample.M)
        exact contMDiff_snd)
      Counterexample.fProj
      Counterexample.contMDiff_fProj
      (fun _ _ => rfl)
      Counterexample.slabIso_M
  exact Counterexample.no_flow_on_M ⟨Fl, hFl_sm, hFl0, hFl_add, hFl_f⟩

end Mathoverflow352937
