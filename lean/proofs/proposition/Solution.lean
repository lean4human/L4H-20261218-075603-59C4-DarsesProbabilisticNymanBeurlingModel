-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

universe u

open D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling

open D5.S3.Observer.Hilbert.DarsesSupportedTargets (RealCarrier q targets targets_tendsto)


private abbrev Sample := PUnit.{u+1}
private noncomputable abbrev pointMass : Measure Sample.{u} := Measure.dirac PUnit.unit

private noncomputable def liftedX (k : ℕ) (α : DarsesParameter) (_ : Sample.{u}) : ℝ :=
  X k α PUnit.unit

private noncomputable def timeRep (β : DarsesParameter) : ℝ → ℝ :=
  (Lp.aestronglyMeasurable (T β : RealCarrier)).mk (T β : RealCarrier)

private noncomputable def liftedTarget (β : DarsesParameter) (z : Sample.{u} × ℝ) : ℝ :=
  timeRep β z.2

private theorem measurable_timeRep (β : DarsesParameter) : Measurable (timeRep β) :=
  (Lp.aestronglyMeasurable (T β : RealCarrier)).measurable_mk

private theorem timeRep_ae (β : DarsesParameter) :
    timeRep β =ᵐ[darsesTime] ((T β : RealCarrier) : ℝ → ℝ) :=
  (Lp.aestronglyMeasurable (T β : RealCarrier)).ae_eq_mk.symm

private theorem snd_preserving :
    MeasurePreserving (Prod.snd : Sample.{u} × ℝ → ℝ)
      (pointMass.{u}.prod darsesTime) darsesTime := by
  haveI : SFinite darsesTime := by
    unfold darsesTime
    infer_instance
  exact measurePreserving_snd

private theorem liftedTarget_memLp (β : DarsesParameter) :
    MemLp (liftedTarget.{u} β) 2 (pointMass.{u}.prod darsesTime) := by
  have h : MemLp (timeRep β) 2 darsesTime :=
    (memLp_congr_ae (timeRep_ae β)).2 (Lp.memLp (T β : RealCarrier))
  exact h.comp_measurePreserving snd_preserving

private theorem integral_snd (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ z : Sample.{u} × ℝ, g z.2 ∂(pointMass.{u}.prod darsesTime)) =
      ∫ t, g t ∂darsesTime := by
  have h := snd_preserving.{u}
  simpa only [h.map_eq] using
    (integral_map_of_stronglyMeasurable (μ := pointMass.{u}.prod darsesTime)
      h.measurable hg.stronglyMeasurable).symm

private theorem integral_mul_eq_inner {f g : ℝ → ℝ} {v w : RealCarrier}
    (hf : f =ᵐ[darsesTime] (v : ℝ → ℝ)) (hg : g =ᵐ[darsesTime] (w : ℝ → ℝ)) :
    (∫ t, f t * g t ∂darsesTime) = inner ℝ v w := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with t ht kt
  simp [ht, kt, RCLike.inner_apply, mul_comm]

private theorem gram_eq {j : ℕ} (g : Fin j → ℝ → ℝ) (v : Fin j → RealCarrier)
    (hg : ∀ i, Measurable (g i)) (hv : ∀ i, g i =ᵐ[darsesTime] (v i : ℝ → ℝ)) :
    darsesGramDet pointMass.{u} (fun i z => g i z.2) = (Matrix.gram ℝ v).det := by
  let G : Matrix (Fin j) (Fin j) ℝ :=
    fun i k => ∫ z : Sample.{u} × ℝ, g i z.2 * g k z.2 ∂(pointMass.{u}.prod darsesTime)
  have hG : G = Matrix.gram ℝ v := by
    ext i k
    change (∫ z : Sample.{u} × ℝ, g i z.2 * g k z.2 ∂(pointMass.{u}.prod darsesTime)) =
      (Matrix.gram ℝ v) i k
    rw [integral_snd (fun t => g i t * g k t) ((hg i).mul (hg k)), Matrix.gram_apply]
    exact integral_mul_eq_inner (hv i) (hv k)
  change @Matrix.det (Fin j) (instDecidableEqFin j) (Fin.fintype j) ℝ Real.commRing G =
    @Matrix.det (Fin j) (Classical.decEq (Fin j)) (Fin.fintype j) ℝ Real.commRing (Matrix.gram ℝ v)
  calc
    _ = @Matrix.det (Fin j) (instDecidableEqFin j) (Fin.fintype j) ℝ Real.commRing (Matrix.gram ℝ v) :=
      congrArg (fun M => @Matrix.det (Fin j) (instDecidableEqFin j) (Fin.fintype j) ℝ Real.commRing M) hG
    _ = _ :=
      congrArg (fun eq => @Matrix.det (Fin j) eq (Fin.fintype j) ℝ Real.commRing (Matrix.gram ℝ v))
        (Subsingleton.elim _ _)

private noncomputable def sourceFn (α : DarsesParameter) (k : ℕ) (t : ℝ) : ℝ :=
  Int.fract (X k α PUnit.unit / t)

private theorem measurable_sourceFn (α : DarsesParameter) (k : ℕ) :
    Measurable (sourceFn α k) :=
  (measurable_const.div measurable_id).fract

private theorem sourceFn_ae (α : DarsesParameter) (k : ℕ) :
    sourceFn α k =ᵐ[darsesTime] (generator k : ℝ → ℝ) :=
  (generator_coe_ae k α PUnit.unit).symm

private theorem gramB_eq (α : DarsesParameter) (j : ℕ) :
    darsesB pointMass.{u} (fun k => liftedX k α) j = B j :=
  gram_eq (fun i => sourceFn α i.val) (basis j)
    (fun i => measurable_sourceFn α i.val) (fun i => sourceFn_ae α i.val)

private theorem gramA_eq (α β : DarsesParameter) (j : ℕ) :
    darsesA pointMass.{u} (fun k => liftedX k α) (liftedTarget β) j = A (T β) j := by
  let g : Fin j → ℝ → ℝ := fun i => sourceFn α i.val
  have hlift :
      Fin.cons (liftedTarget.{u} β) (darsesGenerators (fun k => liftedX k α) j) =
        fun i z => (Fin.cons (timeRep β) g : Fin (j + 1) → ℝ → ℝ) i z.2 := by
    funext i z
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.cons_zero, liftedTarget]
    · simp only [Fin.cons_succ, darsesGenerators, liftedX, g, sourceFn]
  unfold darsesA
  rw [hlift, A_eq_target_first]
  apply gram_eq
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa only [Fin.cons_zero] using measurable_timeRep β
    · simpa only [Fin.cons_succ, g] using measurable_sourceFn α k.val
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa only [Fin.cons_zero] using timeRep_ae β
    · simpa only [Fin.cons_succ, g, basis] using sourceFn_ae α k.val

private theorem norm_sq_eq (β : DarsesParameter) :
    darsesNormSq pointMass.{u} (liftedTarget β) = ‖(T β : RealCarrier)‖ ^ 2 := by
  calc
    darsesNormSq pointMass.{u} (liftedTarget β) =
        ∫ z : Sample.{u} × ℝ, timeRep β z.2 * timeRep β z.2
          ∂(pointMass.{u}.prod darsesTime) := by
      unfold darsesNormSq liftedTarget
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change |timeRep β z.2| ^ 2 = timeRep β z.2 * timeRep β z.2
        exact (sq_abs _).trans (pow_two _)
    _ = ∫ t, timeRep β t * timeRep β t ∂darsesTime :=
      integral_snd _ ((measurable_timeRep β).mul (measurable_timeRep β))
    _ = inner ℝ (T β : RealCarrier) (T β : RealCarrier) :=
      integral_mul_eq_inner (timeRep_ae β) (timeRep_ae β)
    _ = ‖(T β : RealCarrier)‖ ^ 2 := real_inner_self_eq_norm_sq _

private theorem event_eq_univ (α : DarsesParameter) (n : ℕ) :
    darsesEvent (fun k => liftedX.{u} k α) n = Set.univ := by
  have hx (k : ℕ) (ω : Sample.{u}) : liftedX k α ω ≤ 1 := by
    change 1 / ((k : ℝ) + 1) ≤ 1
    exact (div_le_one (by positivity : 0 < (k : ℝ) + 1)).2
      (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hθ (ω : Sample.{u}) (m : ℕ) : darsesTheta (fun k => liftedX k α ω) m ≤ 1 := by
    induction m with
    | zero => exact hx 0 ω
    | succ m hm =>
        change max (darsesTheta (fun k => liftedX k α ω) m) (liftedX (m + 1) α ω) ≤ 1
        exact max_le hm (hx (m + 1) ω)
  exact Set.eq_univ_of_forall fun ω => hθ ω n

private theorem mellin_slice_eq (α β : DarsesParameter) (n : ℕ) (s : ℂ) (ω : Sample.{u}) :
    darsesMellinSlice (fun k => liftedX k α) (liftedTarget β) n s ω =
      fun t => (timeRep β t : ℂ) * (t : ℂ) ^ (s - 1) := by
  funext t
  simp only [darsesMellinSlice, event_eq_univ, Set.indicator_univ, liftedTarget]

private theorem energy_slice_eq (α β : DarsesParameter) (n : ℕ) (ω : Sample.{u}) :
    darsesTailEnergySlice (fun k => liftedX k α) (liftedTarget β) n ω =
      fun t => |timeRep β t| ^ 2 := by
  funext t
  simp only [darsesTailEnergySlice, event_eq_univ, Set.indicator_univ, liftedTarget]

private theorem tail_le_time : darsesTail ≤ darsesTime :=
  Measure.restrict_mono_set volume
    (show Set.Ici (1 : ℝ) ⊆ Set.Ioi 0 from fun _ ht => Set.mem_Ioi.mpr (zero_lt_one.trans_le (Set.mem_Ici.mp ht)))

private theorem mellin_rep_ae (β : DarsesParameter) (s : ℂ) {μ : Measure ℝ}
    (hμ : μ ≤ darsesTime) :
    (fun t => (timeRep β t : ℂ) * (t : ℂ) ^ (s - 1)) =ᵐ[μ] mellinIntegrand (T β) s := by
  filter_upwards [ae_mono hμ (timeRep_ae β)] with t ht
  rw [mellinIntegrand, ht]

private theorem energy_rep_ae (β : DarsesParameter) :
    (fun t => |timeRep β t| ^ 2) =ᵐ[darsesTail] fun t => |(T β : RealCarrier) t| ^ 2 := by
  filter_upwards [ae_mono tail_le_time (timeRep_ae β)] with t ht
  rw [ht]

private theorem mellin_finite (α β : DarsesParameter) (n : ℕ) (s : ℂ)
    (hs : darsesRightStrip s) :
    darsesMellinFinite pointMass.{u} (fun k => liftedX k α) (liftedTarget β) n s := by
  obtain ⟨hfull, htail, henergy⟩ := time_integrable β s hs.1
  unfold darsesMellinFinite
  simp only [mellin_slice_eq, energy_slice_eq]
  exact ⟨Eventually.of_forall (fun _ =>
      ⟨hfull.congr (mellin_rep_ae β s (μ := darsesTime) le_rfl).symm,
       htail.congr (mellin_rep_ae β s tail_le_time).symm, henergy.congr (energy_rep_ae β).symm⟩),
    integrable_const _, integrable_const _, integrable_const _⟩

private theorem model_theta_le (n : ℕ) (α : DarsesParameter) :
    D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling.theta (n + 1) α PUnit.unit ≤ 1 := by
  unfold D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling.theta
  split <;> norm_num

private theorem mellin_eq (α β : DarsesParameter) (n : ℕ) (s : ℂ) :
    darsesMellin pointMass.{u} (fun k => liftedX k α) (liftedTarget β) n s =
      mellin (n + 1) α β s := by
  simp only [darsesMellin, mellin_slice_eq, pointMass,
    D5.S3.Observer.Hilbert.DarsesProbabilisticNymanBeurling.mellin, probability, integral_dirac,
    model_theta_le, ite_true, one_mul]
  exact integral_congr_ae (mellin_rep_ae β s (μ := darsesTime) le_rfl)

private theorem tail_error_eq (α β : DarsesParameter) (n : ℕ) (s : ℂ) :
    darsesTailError pointMass.{u} (fun k => liftedX k α) (liftedTarget β) n s =
      tailError (n + 1) α β s := by
  simp only [darsesTailError, mellin_slice_eq, energy_slice_eq, pointMass, tailError,
    probability, integral_dirac, model_theta_le, ite_true, one_mul]
  rw [integral_congr_ae (mellin_rep_ae β s tail_le_time), integral_congr_ae (energy_rep_ae β)]
  simp only [darsesTail, tailMeasure]

private theorem weighted_liminf :
    liminf (fun n => ENNReal.ofReal (weightedProduct n)) atTop = 0 := by
  let factors (n : ℕ) : ℝ :=
    ∏ j ∈ Finset.Icc 2 n, (1 - epsilon (T (beta n)) j)
  have hgap (n j : ℕ) (hj : j ∈ Finset.Icc 2 n) :
      0 ≤ epsilon (T (beta n)) j ∧ epsilon (T (beta n)) j ≤ 1 := by
    have hj' : 1 ≤ j := (by decide : (1 : ℕ) ≤ 2).trans (Finset.mem_Icc.mp hj).1
    have h := condition6 (beta n) j hj'
    exact ⟨h.2.2.2.1.le, h.2.2.2.2.1.le⟩
  have hfactor (n : ℕ) : 0 ≤ factors n ∧ factors n ≤ 1 := by
    constructor
    · exact Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hgap n j hj).2
    · have hb : factors n ≤ ∏ j ∈ Finset.Icc 2 n, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun j hj => sub_nonneg.mpr (hgap n j hj).2)
          (fun j hj => sub_le_self 1 (hgap n j hj).1)
      simpa only [Finset.prod_const_one] using hb
  have htarg : Tendsto (fun n => (T (beta n) : RealCarrier)) atTop (𝓝 q) := by
    refine targets_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have ht : T (beta n) = targets n := by
      change targets ⌊((max 1 n : ℕ) : ℝ)⌋₊ = targets n
      rw [Nat.floor_natCast, max_eq_right hn]
    rw [ht]
  have hupper : IsBoundedUnder (· ≤ ·) atTop weightedProduct := by
    obtain ⟨C, hC⟩ := (htarg.norm.pow 2).isBoundedUnder_le
    refine ⟨C, ?_⟩
    simp only [eventually_map] at hC ⊢
    filter_upwards [hC] with n hn
    change ‖(T (beta n) : RealCarrier)‖ ^ 2 * factors n ≤ C
    exact (mul_le_of_le_one_right (sq_nonneg _) (hfactor n).2).trans hn
  have hlower : IsBoundedUnder (· ≥ ·) atTop weightedProduct := by
    refine ⟨0, ?_⟩
    simp only [eventually_map]
    exact Eventually.of_forall fun n => mul_nonneg (sq_nonneg _) (hfactor n).1
  have hmap := Monotone.map_liminf_of_continuousAt (F := (atTop : Filter ℕ))
    (show Monotone ENNReal.ofReal from fun _ _ h => ENNReal.ofReal_le_ofReal h)
    weightedProduct ENNReal.continuous_ofReal.continuousAt
    (IsBoundedUnder.isCoboundedUnder_ge hupper) hlower
  rw [condition7, ENNReal.ofReal_zero] at hmap
  exact hmap.symm

private theorem mellin_liminf_pos (s : ℂ) (hs : darsesRightStrip s) :
    0 < liminf (fun n => ENNReal.ofReal ‖mellin n (alpha n) (beta n) s‖) atTop := by
  let g (n : ℕ) := ‖mellin n (alpha n) (beta n) s‖
  obtain ⟨c, hc, hcl⟩ := exists_between (condition4 s hs.1 hs.2)
  have hb : (Filter.map g atTop).IsBounded (· ≥ ·) := by
    refine ⟨0, ?_⟩
    simp only [eventually_map]
    exact Eventually.of_forall (fun n => norm_nonneg (mellin n (alpha n) (beta n) s))
  have he : ∀ᶠ n in atTop, c < g n := by
    have hm : ∀ᶠ y in Filter.map g atTop, c < y :=
      gt_mem_sets_of_limsInf_gt hb (show c < (Filter.map g atTop).limsInf from hcl)
    simpa only [eventually_map] using hm
  refine (ENNReal.ofReal_pos.mpr hc).trans_le ?_
  rw [Filter.le_liminf_iff']
  intro r hr
  filter_upwards [he] with n hn
  exact hr.le.trans (ENNReal.ofReal_le_ofReal hn.le)

private theorem solution : wishpool_target_prop.{u} := by
  classical
  refine ⟨Sample.{u}, inferInstance, pointMass.{u}, inferInstance,
    liftedX, liftedTarget, (fun n => alpha (n + 1)), (fun n => beta (n + 1)),
    (fun j _ β => a (T β) j), (fun j _ => b j), (fun j _ β => epsilon (T β) j),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k α
    exact ⟨measurable_const, integrable_const _,
      Eventually.of_forall (fun _ => X_pos k α PUnit.unit)⟩
  · intro β
    exact ⟨(measurable_timeRep β).comp measurable_snd, liftedTarget_memLp β⟩
  · intro α j
    rw [gramB_eq]
    exact B_pos j
  · intro α β j
    rw [gramA_eq]
    exact A_T_pos β j
  · intro n s hs
    exact mellin_finite (alpha (n + 1)) (beta (n + 1)) n s hs
  · intro j α β
    have h := condition6 β (j + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    simp only [gramA_eq, gramB_eq]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.le⟩
  · simp only [norm_sq_eq]
    change liminf (fun n => ENNReal.ofReal (weightedProduct (n + 1))) atTop = 0
    exact (liminf_nat_add (fun n => ENNReal.ofReal (weightedProduct n)) 1).trans weighted_liminf
  · intro s hs
    constructor
    · simp only [tail_error_eq]
      exact (condition3 s).comp (tendsto_add_atTop_nat 1)
    · simp only [mellin_eq]
      rw [liminf_nat_add (fun n => ENNReal.ofReal ‖mellin n (alpha n) (beta n) s‖) 1]
      exact mellin_liminf_pos s hs



theorem wishpool_solution : wishpool_target_prop.{u} :=
  solution
