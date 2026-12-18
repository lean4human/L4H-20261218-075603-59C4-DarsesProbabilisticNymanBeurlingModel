import Mathlib

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

universe u

abbrev DarsesParameter := {r : ℝ // 0 < r}

noncomputable def darsesTime : Measure ℝ :=
  volume.restrict (Set.Ioi 0)

noncomputable def darsesTail : Measure ℝ :=
  volume.restrict (Set.Ici 1)

def darsesRightStrip (s : ℂ) : Prop :=
  1 / 2 < s.re ∧ s.re < 1

/-- The maximum of the first `n + 1` dilations. Paper index `k + 1` is Lean index `k`. -/
noncomputable def darsesTheta (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | n + 1 => max (darsesTheta x n) (x (n + 1))

def darsesEvent {Ω : Type u} (x : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | darsesTheta (fun k => x k ω) n ≤ 1}

noncomputable def darsesMellinSlice {Ω : Type u} (x : ℕ → Ω → ℝ)
    (T : Ω × ℝ → ℝ) (n : ℕ) (s : ℂ) (ω : Ω) (t : ℝ) : ℂ :=
  (darsesEvent x n).indicator (fun ω' => (T (ω', t) : ℂ) * (t : ℂ) ^ (s - 1)) ω

noncomputable def darsesTailEnergySlice {Ω : Type u} (x : ℕ → Ω → ℝ)
    (T : Ω × ℝ → ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  (darsesEvent x n).indicator (fun ω' => |T (ω', t)| ^ 2) ω

noncomputable def darsesMellin {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ℕ → Ω → ℝ) (T : Ω × ℝ → ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∫ ω, (∫ t, darsesMellinSlice x T n s ω t ∂darsesTime) ∂P

noncomputable def darsesTailError {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ℕ → Ω → ℝ) (T : Ω × ℝ → ℝ) (n : ℕ) (s : ℂ) : ℝ :=
  max (∫ ω, ‖∫ t, darsesMellinSlice x T n s ω t ∂darsesTail‖ ^ 2 ∂P)
      (∫ ω, (∫ t, darsesTailEnergySlice x T n ω t ∂darsesTail) ∂P)

/-- The time integrals exist almost surely and all three expectations are finite. -/
def darsesMellinFinite {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ℕ → Ω → ℝ) (T : Ω × ℝ → ℝ) (n : ℕ) (s : ℂ) : Prop :=
  (∀ᵐ ω ∂P, Integrable (darsesMellinSlice x T n s ω) darsesTime ∧
    Integrable (darsesMellinSlice x T n s ω) darsesTail ∧
    Integrable (darsesTailEnergySlice x T n ω) darsesTail) ∧
  Integrable (fun ω => ∫ t, darsesMellinSlice x T n s ω t ∂darsesTime) P ∧
  Integrable (fun ω => ‖∫ t, darsesMellinSlice x T n s ω t ∂darsesTail‖ ^ 2) P ∧
  Integrable (fun ω => ∫ t, darsesTailEnergySlice x T n ω t ∂darsesTail) P

noncomputable def darsesGenerators {Ω : Type u} (x : ℕ → Ω → ℝ)
    (j : ℕ) : Fin j → Ω × ℝ → ℝ :=
  fun k z => Int.fract (x k.val z.1 / z.2)

/-- Gram determinant using the real inner product on the common product space. -/
noncomputable def darsesGramDet {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    {j : ℕ} (v : Fin j → Ω × ℝ → ℝ) : ℝ :=
  Matrix.det (fun a b => ∫ z, v a z * v b z ∂(P.prod darsesTime) : Matrix (Fin j) (Fin j) ℝ)

noncomputable def darsesA {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ℕ → Ω → ℝ) (T : Ω × ℝ → ℝ) (j : ℕ) : ℝ :=
  darsesGramDet P (Fin.cons T (darsesGenerators x j))

noncomputable def darsesB {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (x : ℕ → Ω → ℝ) (j : ℕ) : ℝ :=
  darsesGramDet P (darsesGenerators x j)

noncomputable def darsesNormSq {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω × ℝ → ℝ) : ℝ :=
  ∫ z, |T z| ^ 2 ∂(P.prod darsesTime)

/-- Sébastien Darses's question in Section 4 of arXiv:2612.18792v1. -/
def wishpool_target_prop : Prop :=
  ∃ Ω : Type u, ∃ sampleSpace : MeasurableSpace Ω,
    letI : MeasurableSpace Ω := sampleSpace
    ∃ P : Measure Ω, ∃ probability : IsProbabilityMeasure P,
      letI : IsProbabilityMeasure P := probability
      ∃ (X : ℕ → DarsesParameter → Ω → ℝ) (T : DarsesParameter → Ω × ℝ → ℝ)
        (alpha beta : ℕ → DarsesParameter)
        (a : ℕ → DarsesParameter → DarsesParameter → ℝ)
        (b : ℕ → DarsesParameter → ℝ)
        (epsilon : ℕ → DarsesParameter → DarsesParameter → ℝ),
        (∀ k α, Measurable (X k α) ∧ Integrable (X k α) P ∧
          (∀ᵐ ω ∂P, 0 < X k α ω)) ∧
        (∀ β, Measurable (T β) ∧ MemLp (T β) 2 (P.prod darsesTime)) ∧
        (∀ α j, 0 < darsesB P (fun k => X k α) j) ∧
        (∀ α β j, 0 < darsesA P (fun k => X k α) (T β) j) ∧
        (∀ n s, darsesRightStrip s →
          darsesMellinFinite P (fun k => X k (alpha n)) (T (beta n)) n s) ∧
        -- (6). Here the Gram families at step j+1 have predecessor j.
        (∀ j α β,
          darsesA P (fun k => X k α) (T β) (j + 1) /
            darsesA P (fun k => X k α) (T β) j ≤ a (j + 1) α β ∧
          a (j + 1) α β < b (j + 1) α ∧
          b (j + 1) α ≤ darsesB P (fun k => X k α) (j + 1) /
            darsesB P (fun k => X k α) j ∧
          0 < epsilon (j + 1) α β ∧ epsilon (j + 1) α β < 1 ∧
          a (j + 1) α β ≤ (1 - epsilon (j + 1) α β) * b (j + 1) α) ∧
        -- (7). Lean stage n is paper stage n+1. The factor index j is the paper index.
        (liminf (fun n =>
          ENNReal.ofReal (darsesNormSq P (T (beta n)) *
            (∏ j ∈ Finset.Icc 2 (n + 1), (1 - epsilon j (alpha n) (beta n))))) atTop = 0) ∧
        -- (3) and (4). Both use the same stage and parameter pair as (7).
        (∀ s, darsesRightStrip s →
          Tendsto (fun n =>
            darsesTailError P (fun k => X k (alpha n)) (T (beta n)) n s) atTop (𝓝 0) ∧
          0 < liminf (fun n => ENNReal.ofReal
            ‖darsesMellin P (fun k => X k (alpha n)) (T (beta n)) n s‖) atTop)
