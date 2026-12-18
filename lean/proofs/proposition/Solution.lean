import Mathlib
import Target

open MeasureTheory Set

private noncomputable abbrev Dinov857B.angleVol : Measure ℝ :=
  volume.restrict (Ico (-Real.pi) Real.pi)

private noncomputable abbrev Dinov857B.actionVol : Measure ℝ :=
  volume.restrict (Ioi (0 : ℝ))

private noncomputable abbrev Dinov857B.base : Measure (Fin 2 → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin 2 => Dinov857B.angleVol.prod Dinov857B.actionVol)

private noncomputable abbrev Dinov857B.actionBase : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin 2 => Dinov857B.actionVol)

private noncomputable def Dinov857B.actSet (j : Fin 2) : Set ℝ :=
  if j = 0 then Ioo (0 : ℝ) 1 else Ioo (1 : ℝ) 2

private noncomputable def Dinov857B.a (j : Fin 2) (J : ℝ) : ℝ :=
  (Dinov857B.actSet j).indicator (fun _ => (1 : ℝ)) J

private noncomputable def Dinov857B.r (J : Fin 2 → ℝ) : ℝ :=
  Finset.prod Finset.univ (fun j : Fin 2 => Dinov857B.a j (J j))

private noncomputable def Dinov857B.G (x : Fin 2 → ℝ × ℝ) : ℝ :=
  Dinov857B.r (fun j => (x j).2) / (2 * Real.pi) ^ 2

private noncomputable def Dinov857B.muAngle : Measure ℝ :=
  Dinov857B.angleVol.withDensity (fun _ => ENNReal.ofReal (1 / (2 * Real.pi)))

private noncomputable def Dinov857B.muAct (j : Fin 2) : Measure ℝ :=
  Dinov857B.actionVol.withDensity (fun J => ENNReal.ofReal (Dinov857B.a j J))

private noncomputable def Dinov857B.muCoord (j : Fin 2) : Measure (ℝ × ℝ) :=
  Dinov857B.muAngle.prod (Dinov857B.muAct j)

private noncomputable def Dinov857B.muLaw : Measure (Fin 2 → ℝ × ℝ) :=
  Measure.pi Dinov857B.muCoord

private noncomputable def Dinov857B.muActionLaw : Measure (Fin 2 → ℝ) :=
  Measure.pi Dinov857B.muAct

private noncomputable def Dinov857B.chart (x : Fin 2 → ℝ × ℝ) : Fin 2 → ℝ × ℝ := fun j =>
  (Real.sqrt (2 * (x j).2) * Real.sin (x j).1, Real.sqrt (2 * (x j).2) * Real.cos (x j).1)

private def Dinov857B.coord (i : Fin 2 × Bool) (x : Fin 2 → ℝ × ℝ) : ℝ :=
  if i.2 then (x i.1).2 else (x i.1).1

private noncomputable def Dinov857B.trig (b : Bool) (θ : ℝ) : ℝ :=
  if b then Real.cos θ else Real.sin θ

private noncomputable def Dinov857B.q1 (b : Bool) (p : ℝ × ℝ) : ℝ :=
  Dinov857B.trig b p.1 * Real.sqrt (2 * p.2)

private lemma Dinov857B.measurableSet_actSet (j : Fin 2) : MeasurableSet (Dinov857B.actSet j) := by
  fin_cases j <;> simp [Dinov857B.actSet, measurableSet_Ioo]

private lemma Dinov857B.actSet_subset_Ioi (j : Fin 2) : Dinov857B.actSet j ⊆ Ioi (0 : ℝ) := by
  fin_cases j
  · intro x hx
    exact hx.1
  · intro x hx
    change x ∈ Ioo (1 : ℝ) 2 at hx
    exact lt_trans zero_lt_one hx.1

private lemma Dinov857B.measurable_a (j : Fin 2) : Measurable (Dinov857B.a j) :=
  measurable_const.indicator (Dinov857B.measurableSet_actSet j)

private lemma Dinov857B.a_nonneg (j : Fin 2) (J : ℝ) : 0 ≤ Dinov857B.a j J := by
  unfold Dinov857B.a
  by_cases h : J ∈ Dinov857B.actSet j <;> simp [h]

private lemma Dinov857B.measurable_r : Measurable Dinov857B.r := by
  unfold Dinov857B.r
  exact Finset.measurable_prod Finset.univ (fun j _ => (Dinov857B.measurable_a j).comp (measurable_pi_apply j))

private lemma Dinov857B.r_nonneg (J : Fin 2 → ℝ) : 0 ≤ Dinov857B.r J :=
  Finset.prod_nonneg (fun j _ => Dinov857B.a_nonneg j (J j))

private lemma Dinov857B.measurable_actionProj :
    Measurable (fun x : Fin 2 → ℝ × ℝ => fun j => (x j).2) :=
  Measurable.of_eval (fun j => measurable_snd.comp (measurable_pi_apply j))

private lemma Dinov857B.measurable_G : Measurable Dinov857B.G :=
  (Dinov857B.measurable_r.comp Dinov857B.measurable_actionProj).div_const _

private lemma Dinov857B.G_nonneg (x : Fin 2 → ℝ × ℝ) : 0 ≤ Dinov857B.G x :=
  div_nonneg (Dinov857B.r_nonneg _) (by positivity)

private lemma Dinov857B.muAct_eq_restrict (j : Fin 2) :
    Dinov857B.muAct j = volume.restrict (Dinov857B.actSet j) := by
  unfold Dinov857B.muAct Dinov857B.a Dinov857B.actionVol
  have hfun : (fun J => ENNReal.ofReal ((Dinov857B.actSet j).indicator (fun _ => (1 : ℝ)) J)) =
      (Dinov857B.actSet j).indicator (1 : ℝ → ENNReal) := by
    funext J
    by_cases h : J ∈ Dinov857B.actSet j <;> simp [h]
  rw [hfun, withDensity_indicator_one (Dinov857B.measurableSet_actSet j),
      Measure.restrict_restrict (Dinov857B.measurableSet_actSet j),
      inter_eq_self_of_subset_left (Dinov857B.actSet_subset_Ioi j)]

private lemma Dinov857B.isProb_muAct (j : Fin 2) : IsProbabilityMeasure (Dinov857B.muAct j) := by
  constructor
  rw [Dinov857B.muAct_eq_restrict, Measure.restrict_apply_univ]
  fin_cases j
  · simp [Dinov857B.actSet, Real.volume_Ioo]
  · change volume (Ioo (1 : ℝ) 2) = 1
    rw [Real.volume_Ioo]
    norm_num

private lemma Dinov857B.muAngle_eq_smul :
    Dinov857B.muAngle = ENNReal.ofReal (1 / (2 * Real.pi)) • Dinov857B.angleVol := by
  unfold Dinov857B.muAngle
  rw [withDensity_const]

private lemma Dinov857B.isProb_muAngle : IsProbabilityMeasure Dinov857B.muAngle := by
  constructor
  rw [Dinov857B.muAngle_eq_smul, Measure.smul_apply, smul_eq_mul,
      Dinov857B.angleVol, Measure.restrict_apply_univ, Real.volume_Ico]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hsub, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hpi.ne', ENNReal.ofReal_one]

private lemma Dinov857B.isProb_muCoord (j : Fin 2) : IsProbabilityMeasure (Dinov857B.muCoord j) := by
  haveI := Dinov857B.isProb_muAngle
  haveI := Dinov857B.isProb_muAct j
  unfold Dinov857B.muCoord
  infer_instance

private lemma Dinov857B.isProb_muLaw : IsProbabilityMeasure Dinov857B.muLaw := by
  haveI : ∀ j, IsProbabilityMeasure (Dinov857B.muCoord j) := Dinov857B.isProb_muCoord
  unfold Dinov857B.muLaw
  infer_instance

private lemma Dinov857B.isProb_muActionLaw : IsProbabilityMeasure Dinov857B.muActionLaw := by
  haveI : ∀ j, IsProbabilityMeasure (Dinov857B.muAct j) := Dinov857B.isProb_muAct
  unfold Dinov857B.muActionLaw
  infer_instance

private lemma Dinov857B.r_eq_indicator (J : Fin 2 → ℝ) :
    Dinov857B.r J = (Set.univ.pi Dinov857B.actSet).indicator (fun _ => (1 : ℝ)) J := by
  unfold Dinov857B.r Dinov857B.a
  rw [Fin.prod_univ_two]
  by_cases h0 : J 0 ∈ Dinov857B.actSet 0 <;> by_cases h1 : J 1 ∈ Dinov857B.actSet 1
  · have hmem : J ∈ Set.univ.pi Dinov857B.actSet := by
      intro j _
      fin_cases j
      · exact h0
      · exact h1
    simp [h0, h1, hmem]
  · have hmem : J ∉ Set.univ.pi Dinov857B.actSet := fun hm => h1 (hm 1 (mem_univ 1))
    simp [h0, h1, hmem]
  · have hmem : J ∉ Set.univ.pi Dinov857B.actSet := fun hm => h0 (hm 0 (mem_univ 0))
    simp [h0, h1, hmem]
  · have hmem : J ∉ Set.univ.pi Dinov857B.actSet := fun hm => h0 (hm 0 (mem_univ 0))
    simp [h0, h1, hmem]

private lemma Dinov857B.actionLaw_eq :
    Dinov857B.actionBase.withDensity (fun J => ENNReal.ofReal (Dinov857B.r J)) =
      Dinov857B.muActionLaw := by
  have hS : MeasurableSet (Set.univ.pi Dinov857B.actSet) :=
    MeasurableSet.univ_pi Dinov857B.measurableSet_actSet
  have hfun : (fun J => ENNReal.ofReal (Dinov857B.r J)) =
      (Set.univ.pi Dinov857B.actSet).indicator (1 : (Fin 2 → ℝ) → ENNReal) := by
    funext J
    rw [Dinov857B.r_eq_indicator]
    by_cases h : J ∈ Set.univ.pi Dinov857B.actSet <;> simp [h]
  rw [hfun, withDensity_indicator_one hS]
  haveI : ∀ j, IsProbabilityMeasure (Dinov857B.muAct j) := Dinov857B.isProb_muAct
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
      Dinov857B.actionBase, Measure.pi_pi]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Dinov857B.muAct_eq_restrict, Dinov857B.actionVol,
      Measure.restrict_apply (hs j), Measure.restrict_apply ((hs j).inter (Dinov857B.measurableSet_actSet j)),
      Set.inter_assoc, Set.inter_eq_self_of_subset_left (Dinov857B.actSet_subset_Ioi j)]

private def Dinov857B.suppSet : Set (Fin 2 → ℝ × ℝ) :=
  Set.univ.pi (fun j => Set.univ ×ˢ Dinov857B.actSet j)

private lemma Dinov857B.measurableSet_suppSet : MeasurableSet Dinov857B.suppSet :=
  MeasurableSet.univ_pi (fun j => MeasurableSet.univ.prod (Dinov857B.measurableSet_actSet j))

private lemma Dinov857B.G_eq_indicator (x : Fin 2 → ℝ × ℝ) :
    Dinov857B.G x = Dinov857B.suppSet.indicator (fun _ => 1 / (2 * Real.pi) ^ 2) x := by
  unfold Dinov857B.G
  rw [Dinov857B.r_eq_indicator]
  have hiff : (fun j => (x j).2) ∈ Set.univ.pi Dinov857B.actSet ↔ x ∈ Dinov857B.suppSet := by
    simp [Dinov857B.suppSet]
  by_cases h : x ∈ Dinov857B.suppSet
  · have h' : (fun j => (x j).2) ∈ Set.univ.pi Dinov857B.actSet := hiff.mpr h
    simp [h, h']
  · have h' : (fun j => (x j).2) ∉ Set.univ.pi Dinov857B.actSet := fun hm => h (hiff.mp hm)
    simp [h, h']

private lemma Dinov857B.law_eq :
    Dinov857B.base.withDensity (fun x => ENNReal.ofReal (Dinov857B.G x)) =
      Dinov857B.muLaw := by
  have hfun : (fun x => ENNReal.ofReal (Dinov857B.G x)) =
      fun x => ENNReal.ofReal (1 / (2 * Real.pi) ^ 2) *
        Dinov857B.suppSet.indicator (1 : (Fin 2 → ℝ × ℝ) → ENNReal) x := by
    funext x
    rw [Dinov857B.G_eq_indicator]
    by_cases h : x ∈ Dinov857B.suppSet <;> simp [h]
  rw [hfun]
  haveI := Dinov857B.isProb_muAngle
  haveI : ∀ j, IsProbabilityMeasure (Dinov857B.muAct j) := Dinov857B.isProb_muAct
  haveI : ∀ j, IsProbabilityMeasure (Dinov857B.muCoord j) := Dinov857B.isProb_muCoord
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      lintegral_const_mul _ (measurable_one.indicator Dinov857B.measurableSet_suppSet),
      lintegral_indicator_one Dinov857B.measurableSet_suppSet,
      Measure.restrict_apply Dinov857B.measurableSet_suppSet,
      Set.inter_comm,
      Dinov857B.suppSet, ← Set.pi_inter_distrib, Dinov857B.base, Measure.pi_pi]
  have hsq : ENNReal.ofReal (1 / (2 * Real.pi) ^ 2) =
      ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal (1 / (2 * Real.pi)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hsq, Fin.prod_univ_two, Fin.prod_univ_two]
  have hterm : ∀ j : Fin 2,
      ENNReal.ofReal (1 / (2 * Real.pi)) *
        (Dinov857B.angleVol.prod Dinov857B.actionVol) (s j ∩ (Set.univ ×ˢ Dinov857B.actSet j)) =
      Dinov857B.muCoord j (s j) := by
    intro j
    rw [Dinov857B.muCoord, Dinov857B.muAngle_eq_smul, Measure.prod_smul_left, Measure.smul_apply,
        smul_eq_mul]
    congr 1
    rw [← Measure.restrict_apply (hs j), ← Measure.prod_restrict, Measure.restrict_univ]
    congr 2
    rw [Dinov857B.muAct_eq_restrict, Dinov857B.actionVol,
        Measure.restrict_restrict (Dinov857B.measurableSet_actSet j),
        Set.inter_eq_self_of_subset_left (Dinov857B.actSet_subset_Ioi j)]
  rw [← hterm 0, ← hterm 1]
  ring

private lemma Dinov857B.map_actionProj :
    Measure.map (fun x : Fin 2 → ℝ × ℝ => fun j => (x j).2) Dinov857B.muLaw =
      Dinov857B.muActionLaw := by
  haveI := Dinov857B.isProb_muAngle
  haveI : ∀ j, IsProbabilityMeasure (Dinov857B.muAct j) := Dinov857B.isProb_muAct
  haveI : ∀ j, IsProbabilityMeasure (Dinov857B.muCoord j) := Dinov857B.isProb_muCoord
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply Dinov857B.measurable_actionProj (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin 2 → ℝ × ℝ => fun j => (x j).2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j => Set.univ ×ˢ s j) := by
    ext x
    simp
  rw [hpre, Dinov857B.muLaw, Measure.pi_pi]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Dinov857B.muCoord, Measure.prod_prod, measure_univ, one_mul]

private lemma Dinov857B.integrable_entropy :
    Integrable (fun x => Dinov857B.G x * Real.log (Dinov857B.G x)) Dinov857B.base := by
  have hfun : (fun x => Dinov857B.G x * Real.log (Dinov857B.G x)) =
      Dinov857B.suppSet.indicator (fun _ => (1 / (2 * Real.pi) ^ 2) * Real.log (1 / (2 * Real.pi) ^ 2)) := by
    funext x
    rw [Dinov857B.G_eq_indicator]
    by_cases h : x ∈ Dinov857B.suppSet <;> simp [h]
  rw [hfun, integrable_indicator_iff Dinov857B.measurableSet_suppSet]
  refine integrableOn_const (hs := ?_)
  rw [Dinov857B.suppSet, Dinov857B.base, Measure.pi_pi]
  refine (ENNReal.prod_lt_top (fun j _ => ?_)).ne
  rw [Measure.prod_prod, Dinov857B.angleVol, Dinov857B.actionVol,
      Measure.restrict_apply_univ, Measure.restrict_apply (Dinov857B.measurableSet_actSet j),
      Set.inter_eq_self_of_subset_left (Dinov857B.actSet_subset_Ioi j), Real.volume_Ico]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  fin_cases j
  · simp [Dinov857B.actSet, Real.volume_Ioo]
  · change volume (Ioo (1 : ℝ) 2) < ⊤
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top

private lemma Dinov857B.measurable_chart : Measurable Dinov857B.chart := by
  refine Measurable.of_eval (fun j => ?_)
  have h1 : Measurable (fun x : Fin 2 → ℝ × ℝ => (x j).1) :=
    measurable_fst.comp (measurable_pi_apply j)
  have h2 : Measurable (fun x : Fin 2 → ℝ × ℝ => (x j).2) :=
    measurable_snd.comp (measurable_pi_apply j)
  have hrad : Measurable (fun x : Fin 2 → ℝ × ℝ => Real.sqrt (2 * (x j).2)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.mul h2)
  exact (hrad.mul (Real.continuous_sin.measurable.comp h1)).prodMk
    (hrad.mul (Real.continuous_cos.measurable.comp h1))

private lemma Dinov857B.measurable_coord (i : Fin 2 × Bool) : Measurable (Dinov857B.coord i) := by
  unfold Dinov857B.coord
  cases i.2
  · exact measurable_fst.comp (measurable_pi_apply i.1)
  · exact measurable_snd.comp (measurable_pi_apply i.1)

private lemma Dinov857B.coord_chart (i : Fin 2 × Bool) (x : Fin 2 → ℝ × ℝ) :
    Dinov857B.coord i (Dinov857B.chart x) = Dinov857B.q1 i.2 (x i.1) := by
  unfold Dinov857B.coord Dinov857B.chart Dinov857B.q1 Dinov857B.trig
  cases i.2 <;> simp [mul_comm]

private lemma Dinov857B.ae_suppSet : ∀ᵐ x ∂Dinov857B.muLaw, x ∈ Dinov857B.suppSet := by
  haveI := Dinov857B.isProb_muLaw
  haveI := Dinov857B.isProb_muAngle
  haveI : ∀ j, IsProbabilityMeasure (Dinov857B.muAct j) := Dinov857B.isProb_muAct
  haveI : ∀ j, IsProbabilityMeasure (Dinov857B.muCoord j) := Dinov857B.isProb_muCoord
  rw [ae_iff]
  have h1 : Dinov857B.muLaw Dinov857B.suppSet = 1 := by
    rw [Dinov857B.suppSet, Dinov857B.muLaw, Measure.pi_pi]
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [Dinov857B.muCoord, Measure.prod_prod, measure_univ, one_mul,
        Dinov857B.muAct_eq_restrict, Measure.restrict_apply (Dinov857B.measurableSet_actSet j),
        Set.inter_self]
    fin_cases j
    · simp [Dinov857B.actSet, Real.volume_Ioo]
    · change volume (Ioo (1 : ℝ) 2) = 1
      rw [Real.volume_Ioo]
      norm_num
  have hc : Dinov857B.muLaw Dinov857B.suppSetᶜ = 0 := by
    rw [measure_compl Dinov857B.measurableSet_suppSet (measure_ne_top _ _), measure_univ, h1, tsub_self]
  exact hc

private lemma Dinov857B.memLp_coord (i : Fin 2 × Bool) :
    MemLp (Dinov857B.coord i) 2 (Measure.map Dinov857B.chart Dinov857B.muLaw) := by
  haveI := Dinov857B.isProb_muLaw
  rw [memLp_map_measure_iff (Dinov857B.measurable_coord i).aestronglyMeasurable
      Dinov857B.measurable_chart.aemeasurable]
  refine MemLp.of_bound ((Dinov857B.measurable_coord i).comp Dinov857B.measurable_chart).aestronglyMeasurable 2 ?_
  filter_upwards [Dinov857B.ae_suppSet] with x hx
  have hact : (x i.1).2 ∈ Dinov857B.actSet i.1 := (hx i.1 (mem_univ _)).2
  have hle2 : (x i.1).2 ≤ 2 := by
    have hact' : (x i.1).2 ∈ Dinov857B.actSet i.1 := hact
    rcases i with ⟨j, b⟩
    fin_cases j
    · change (x 0).2 ∈ Ioo (0 : ℝ) 1 at hact'
      change (x 0).2 ≤ 2
      linarith [hact'.2]
    · change (x 1).2 ∈ Ioo (1 : ℝ) 2 at hact'
      change (x 1).2 ≤ 2
      linarith [hact'.2]
  have hrad : Real.sqrt (2 * (x i.1).2) ≤ 2 := by
    calc Real.sqrt (2 * (x i.1).2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by norm_num
  have htrig : |Dinov857B.trig i.2 (x i.1).1| ≤ 1 := by
    unfold Dinov857B.trig
    cases i.2
    · exact Real.abs_sin_le_one _
    · exact Real.abs_cos_le_one _
  change ‖Dinov857B.coord i (Dinov857B.chart x)‖ ≤ 2
  rw [Dinov857B.coord_chart, Dinov857B.q1, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  calc |Dinov857B.trig i.2 (x i.1).1| * Real.sqrt (2 * (x i.1).2)
      ≤ 1 * 2 := mul_le_mul htrig hrad (Real.sqrt_nonneg _) zero_le_one
    _ = 2 := one_mul 2

private lemma Dinov857B.integral_muAngle (f : ℝ → ℝ) :
    ∫ θ, f θ ∂Dinov857B.muAngle = (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ := by
  rw [Dinov857B.muAngle_eq_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, Dinov857B.angleVol,
      MeasureTheory.integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private lemma Dinov857B.int_sin : ∫ θ in (-Real.pi)..Real.pi, Real.sin θ = 0 := by
  rw [integral_sin, Real.cos_neg, sub_self]

private lemma Dinov857B.int_cos : ∫ θ in (-Real.pi)..Real.pi, Real.cos θ = 0 := by
  rw [integral_cos, Real.sin_pi, Real.sin_neg, Real.sin_pi, neg_zero, sub_self]

private lemma Dinov857B.int_sin_cos :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin θ * Real.cos θ = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t => -(Real.cos t ^ 2 / 2)) (Real.sin x * Real.cos x) x := by
    intro x _
    have h1 := ((Real.hasDerivAt_cos x).pow 2).div_const 2
    have h2 := h1.neg
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun t => Real.sin t * Real.cos t) volume (-Real.pi) Real.pi :=
    (Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.cos_neg, sub_self]

private lemma Dinov857B.int_sin_sq :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin θ * Real.sin θ = Real.pi := by
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t => t / 2 - Real.sin (2 * t) / 4) (Real.sin x * Real.sin x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * x) * 2 / 4) x := by
      have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      exact ((Real.hasDerivAt_sin (2 * x)).comp x hlin).div_const 4
    have hsub := h1.sub h2
    have heq : (1 / 2 : ℝ) - Real.cos (2 * x) * 2 / 4 = Real.sin x * Real.sin x := by
      rw [Real.cos_two_mul]
      have hsc := Real.sin_sq_add_cos_sq x
      linarith [sq (Real.sin x), sq (Real.cos x)]
    rwa [heq] at hsub
  have hint : IntervalIntegrable (fun t => Real.sin t * Real.sin t) volume (-Real.pi) Real.pi :=
    (Real.continuous_sin.mul Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : Real.sin (2 * Real.pi) = 0 := by
    simpa [two_mul] using Real.sin_two_pi
  have h2 : Real.sin (2 * -Real.pi) = 0 := by
    rw [mul_neg, Real.sin_neg, h1, neg_zero]
  rw [h1, h2]
  ring

private lemma Dinov857B.int_cos_sq :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ * Real.cos θ = Real.pi := by
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t => t / 2 + Real.sin (2 * t) / 4) (Real.cos x * Real.cos x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * x) * 2 / 4) x := by
      have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      exact ((Real.hasDerivAt_sin (2 * x)).comp x hlin).div_const 4
    have hadd := h1.add h2
    have heq : (1 / 2 : ℝ) + Real.cos (2 * x) * 2 / 4 = Real.cos x * Real.cos x := by
      rw [Real.cos_two_mul]
      ring
    rwa [heq] at hadd
  have hint : IntervalIntegrable (fun t => Real.cos t * Real.cos t) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.mul Real.continuous_cos).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : Real.sin (2 * Real.pi) = 0 := by
    simpa [two_mul] using Real.sin_two_pi
  have h2 : Real.sin (2 * -Real.pi) = 0 := by
    rw [mul_neg, Real.sin_neg, h1, neg_zero]
  rw [h1, h2]
  ring

private lemma Dinov857B.int_muAngle_trig (b : Bool) :
    ∫ θ, Dinov857B.trig b θ ∂Dinov857B.muAngle = 0 := by
  rw [Dinov857B.integral_muAngle]
  cases b
  · simp [Dinov857B.trig, Dinov857B.int_sin]
  · simp [Dinov857B.trig, Dinov857B.int_cos]

private lemma Dinov857B.int_muAngle_trig_mul (b1 b2 : Bool) :
    ∫ θ, Dinov857B.trig b1 θ * Dinov857B.trig b2 θ ∂Dinov857B.muAngle =
      if b1 = b2 then (1 / 2 : ℝ) else 0 := by
  rw [Dinov857B.integral_muAngle]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  cases b1 <;> cases b2
  · simp only [Dinov857B.trig, Bool.false_eq_true, ↓reduceIte, Dinov857B.int_sin_sq]
    field_simp
  · simp only [Dinov857B.trig, Bool.false_eq_true, ↓reduceIte, Dinov857B.int_sin_cos, mul_zero]
  · have hcomm : (fun θ => Real.cos θ * Real.sin θ) = (fun θ => Real.sin θ * Real.cos θ) := by
      funext θ; ring
    simp [Dinov857B.trig, hcomm, Dinov857B.int_sin_cos]
  · simp only [Dinov857B.trig, ↓reduceIte, Dinov857B.int_cos_sq]
    field_simp

private lemma Dinov857B.int_muAct_two_mul (j : Fin 2) :
    ∫ J, Real.sqrt (2 * J) * Real.sqrt (2 * J) ∂(Dinov857B.muAct j) =
      if j = 0 then (1 : ℝ) else 3 := by
  rw [Dinov857B.muAct_eq_restrict]
  have hae : ∀ᵐ J ∂(volume.restrict (Dinov857B.actSet j)),
      Real.sqrt (2 * J) * Real.sqrt (2 * J) = 2 * J := by
    filter_upwards [ae_restrict_mem (Dinov857B.measurableSet_actSet j)] with J hJ
    have hJ0 : 0 < J := Dinov857B.actSet_subset_Ioi j hJ
    have hpos : 0 ≤ 2 * J := by linarith
    exact Real.mul_self_sqrt hpos
  rw [integral_congr_ae hae]
  have hderiv : ∀ a b : ℝ, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    intro a b x _
    simpa using (hasDerivAt_pow 2 x)
  fin_cases j
  · change ∫ a in Ioo (0 : ℝ) 1, 2 * a = 1
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv 0 1)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]
    norm_num
  · change ∫ a in Ioo (1 : ℝ) 2, 2 * a = 3
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv 1 2)
          ((continuous_const.mul continuous_id).intervalIntegrable 1 2)]
    norm_num

private lemma Dinov857B.int_q1 (j : Fin 2) (b : Bool) :
    ∫ p, Dinov857B.q1 b p ∂(Dinov857B.muCoord j) = 0 := by
  haveI := Dinov857B.isProb_muAngle
  haveI := Dinov857B.isProb_muAct j
  unfold Dinov857B.muCoord Dinov857B.q1
  rw [MeasureTheory.integral_prod_mul (f := Dinov857B.trig b) (g := fun J => Real.sqrt (2 * J)),
      Dinov857B.int_muAngle_trig, zero_mul]

private lemma Dinov857B.int_q1_mul (j : Fin 2) (b1 b2 : Bool) :
    ∫ p, Dinov857B.q1 b1 p * Dinov857B.q1 b2 p ∂(Dinov857B.muCoord j) =
      if b1 = b2 then (if j = 0 then (1 / 2 : ℝ) else 3 / 2) else 0 := by
  haveI := Dinov857B.isProb_muAngle
  haveI := Dinov857B.isProb_muAct j
  unfold Dinov857B.muCoord Dinov857B.q1
  have hfun : (fun p : ℝ × ℝ =>
      (Dinov857B.trig b1 p.1 * Real.sqrt (2 * p.2)) *
      (Dinov857B.trig b2 p.1 * Real.sqrt (2 * p.2))) =
      fun p : ℝ × ℝ =>
        (Dinov857B.trig b1 p.1 * Dinov857B.trig b2 p.1) *
        (Real.sqrt (2 * p.2) * Real.sqrt (2 * p.2)) := by
    funext p; ring
  rw [hfun, MeasureTheory.integral_prod_mul
      (f := fun θ => Dinov857B.trig b1 θ * Dinov857B.trig b2 θ)
      (g := fun J => Real.sqrt (2 * J) * Real.sqrt (2 * J)),
      Dinov857B.int_muAngle_trig_mul, Dinov857B.int_muAct_two_mul]
  split_ifs <;> norm_num

private lemma Dinov857B.int_coord_chart (i : Fin 2 × Bool) :
    ∫ x, Dinov857B.coord i (Dinov857B.chart x) ∂Dinov857B.muLaw = 0 := by
  haveI : ∀ j, IsProbabilityMeasure (Dinov857B.muCoord j) := Dinov857B.isProb_muCoord
  have hmp : MeasurePreserving (Function.eval i.1) Dinov857B.muLaw (Dinov857B.muCoord i.1) :=
    MeasureTheory.measurePreserving_eval Dinov857B.muCoord i.1
  have hfun : (fun x => Dinov857B.coord i (Dinov857B.chart x)) =
      fun x => Dinov857B.q1 i.2 (Function.eval i.1 x) := by
    funext x
    exact Dinov857B.coord_chart i x
  have hq1 : Measurable (Dinov857B.q1 i.2) := by
    unfold Dinov857B.q1 Dinov857B.trig
    cases i.2
    · exact (Real.continuous_sin.measurable.comp measurable_fst).mul
        (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd))
    · exact (Real.continuous_cos.measurable.comp measurable_fst).mul
        (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd))
  rw [hfun, ← integral_map hmp.measurable.aemeasurable hq1.aestronglyMeasurable,
      hmp.map_eq, Dinov857B.int_q1]

private lemma Dinov857B.cov_eq (i k : Fin 2 × Bool) :
    ProbabilityTheory.covariance (Dinov857B.coord i) (Dinov857B.coord k)
        (Measure.map Dinov857B.chart Dinov857B.muLaw) =
      if i = k then (if i.1 = 0 then (1 / 2 : ℝ) else 3 / 2) else 0 := by
  haveI := Dinov857B.isProb_muLaw
  haveI : ∀ j, IsProbabilityMeasure (Dinov857B.muCoord j) := Dinov857B.isProb_muCoord
  rw [ProbabilityTheory.covariance_eq_sub (Dinov857B.memLp_coord i) (Dinov857B.memLp_coord k)]
  have hi_mean : ∫ y, Dinov857B.coord i y ∂(Measure.map Dinov857B.chart Dinov857B.muLaw) = 0 := by
    rw [integral_map Dinov857B.measurable_chart.aemeasurable
        (Dinov857B.measurable_coord i).aestronglyMeasurable]
    exact Dinov857B.int_coord_chart i
  have hk_mean : ∫ y, Dinov857B.coord k y ∂(Measure.map Dinov857B.chart Dinov857B.muLaw) = 0 := by
    rw [integral_map Dinov857B.measurable_chart.aemeasurable
        (Dinov857B.measurable_coord k).aestronglyMeasurable]
    exact Dinov857B.int_coord_chart k
  rw [hi_mean, hk_mean, mul_zero, sub_zero,
      integral_map Dinov857B.measurable_chart.aemeasurable
        ((Dinov857B.measurable_coord i).mul (Dinov857B.measurable_coord k)).aestronglyMeasurable]
  simp only [Pi.mul_apply]
  have hfun : (fun x => Dinov857B.coord i (Dinov857B.chart x) * Dinov857B.coord k (Dinov857B.chart x)) =
      fun x => Dinov857B.q1 i.2 (x i.1) * Dinov857B.q1 k.2 (x k.1) := by
    funext x
    rw [Dinov857B.coord_chart, Dinov857B.coord_chart]
  rw [hfun]
  by_cases hik1 : i.1 = k.1
  · have hmp : MeasurePreserving (Function.eval i.1) Dinov857B.muLaw (Dinov857B.muCoord i.1) :=
      MeasureTheory.measurePreserving_eval Dinov857B.muCoord i.1
    have hfun2 : (fun x : Fin 2 → ℝ × ℝ => Dinov857B.q1 i.2 (x i.1) * Dinov857B.q1 k.2 (x k.1)) =
        fun x => (Dinov857B.q1 i.2 * Dinov857B.q1 k.2) (Function.eval i.1 x) := by
      funext x
      rw [hik1]
      rfl
    have hq1 : ∀ b : Bool, Measurable (Dinov857B.q1 b) := fun b => by
      unfold Dinov857B.q1 Dinov857B.trig
      cases b
      · exact (Real.continuous_sin.measurable.comp measurable_fst).mul
          (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd))
      · exact (Real.continuous_cos.measurable.comp measurable_fst).mul
          (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd))
    rw [hfun2, ← integral_map hmp.measurable.aemeasurable
        ((hq1 i.2).mul (hq1 k.2)).aestronglyMeasurable, hmp.map_eq]
    simp only [Pi.mul_apply]
    rw [Dinov857B.int_q1_mul]
    by_cases hik2 : i.2 = k.2
    · have heq : i = k := Prod.ext hik1 hik2
      simp [heq, hik2]
    · have hne : i ≠ k := fun h => hik2 (congrArg Prod.snd h)
      simp [hne, hik2]
  · have hne : i ≠ k := fun h => hik1 (congrArg Prod.fst h)
    simp only [hne, ↓reduceIte]
    have hmp : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ × ℝ))
        Dinov857B.muLaw ((Dinov857B.muCoord 0).prod (Dinov857B.muCoord 1)) :=
      MeasureTheory.measurePreserving_piFinTwo Dinov857B.muCoord
    have hq1 : ∀ b : Bool, Measurable (Dinov857B.q1 b) := fun b => by
      unfold Dinov857B.q1 Dinov857B.trig
      cases b
      · exact (Real.continuous_sin.measurable.comp measurable_fst).mul
          (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd))
      · exact (Real.continuous_cos.measurable.comp measurable_fst).mul
          (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd))
    rcases i with ⟨i1, i2⟩
    rcases k with ⟨k1, k2⟩
    dsimp only at hik1 ⊢
    fin_cases i1 <;> fin_cases k1
    · exact absurd rfl hik1
    · have hfun2 : (fun x : Fin 2 → ℝ × ℝ => Dinov857B.q1 i2 (x 0) * Dinov857B.q1 k2 (x 1)) =
          fun x => (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Dinov857B.q1 i2 p.1 * Dinov857B.q1 k2 p.2)
            (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ × ℝ) x) := by
        funext x; rfl
      have hgm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Dinov857B.q1 i2 p.1 * Dinov857B.q1 k2 p.2) :=
        ((hq1 i2).comp measurable_fst).mul ((hq1 k2).comp measurable_snd)
      change ∫ x, Dinov857B.q1 i2 (x 0) * Dinov857B.q1 k2 (x 1) ∂Dinov857B.muLaw = 0
      rw [hfun2, ← integral_map hmp.measurable.aemeasurable hgm.aestronglyMeasurable, hmp.map_eq,
          MeasureTheory.integral_prod_mul (f := Dinov857B.q1 i2) (g := Dinov857B.q1 k2),
          Dinov857B.int_q1, zero_mul]
    · have hfun2 : (fun x : Fin 2 → ℝ × ℝ => Dinov857B.q1 i2 (x 1) * Dinov857B.q1 k2 (x 0)) =
          fun x => (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Dinov857B.q1 k2 p.1 * Dinov857B.q1 i2 p.2)
            (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ × ℝ) x) := by
        funext x; exact mul_comm _ _
      have hgm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Dinov857B.q1 k2 p.1 * Dinov857B.q1 i2 p.2) :=
        ((hq1 k2).comp measurable_fst).mul ((hq1 i2).comp measurable_snd)
      change ∫ x, Dinov857B.q1 i2 (x 1) * Dinov857B.q1 k2 (x 0) ∂Dinov857B.muLaw = 0
      rw [hfun2, ← integral_map hmp.measurable.aemeasurable hgm.aestronglyMeasurable, hmp.map_eq,
          MeasureTheory.integral_prod_mul (f := Dinov857B.q1 k2) (g := Dinov857B.q1 i2),
          Dinov857B.int_q1, zero_mul]
    · exact absurd rfl hik1

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hprop
  have h2 := hprop 2 (le_refl 2)
  dsimp only at h2
  let s : ℝ := -(∫ x, Dinov857B.G x * Real.log (Dinov857B.G x) ∂Dinov857B.base)
  haveI := Dinov857B.isProb_muActionLaw
  haveI := Dinov857B.isProb_muLaw
  have hact_prob : IsProbabilityMeasure
      (Dinov857B.actionBase.withDensity (fun J => ENNReal.ofReal (Dinov857B.r J))) := by
    rw [Dinov857B.actionLaw_eq]
    exact Dinov857B.isProb_muActionLaw
  have hlaw_prob : IsProbabilityMeasure
      (Dinov857B.base.withDensity (fun x => ENNReal.ofReal (Dinov857B.G x))) := by
    rw [Dinov857B.law_eq]
    exact Dinov857B.isProb_muLaw
  have hcov_diag :
      (fun i k : Fin 2 × Bool =>
        ProbabilityTheory.covariance (Dinov857B.coord i) (Dinov857B.coord k)
          (Measure.map Dinov857B.chart
            (Dinov857B.base.withDensity (fun x => ENNReal.ofReal (Dinov857B.G x))))) =
      Matrix.diagonal (fun i : Fin 2 × Bool => if i.1 = 0 then (1 / 2 : ℝ) else 3 / 2) := by
    ext i k
    rw [Dinov857B.law_eq, Dinov857B.cov_eq, Matrix.diagonal_apply]
  have hposdef :
      Matrix.PosDef
        (fun i k : Fin 2 × Bool =>
          ProbabilityTheory.covariance (Dinov857B.coord i) (Dinov857B.coord k)
            (Measure.map Dinov857B.chart
              (Dinov857B.base.withDensity (fun x => ENNReal.ofReal (Dinov857B.G x))))) := by
    rw [hcov_diag]
    rw [Matrix.posDef_diagonal_iff]
    intro i
    split_ifs <;> norm_num
  have hadm :
      Measurable Dinov857B.G ∧
      (∀ᵐ x ∂Dinov857B.base, 0 ≤ Dinov857B.G x) ∧
      IsProbabilityMeasure (Dinov857B.base.withDensity (fun x => ENNReal.ofReal (Dinov857B.G x))) ∧
      Measure.map (fun x : Fin 2 → ℝ × ℝ => fun j => (x j).2)
        (Dinov857B.base.withDensity (fun x => ENNReal.ofReal (Dinov857B.G x))) =
        Dinov857B.actionBase.withDensity (fun J => ENNReal.ofReal (Dinov857B.r J)) ∧
      Integrable (fun x => Dinov857B.G x * Real.log (Dinov857B.G x)) Dinov857B.base ∧
      s ≤ -(∫ x, Dinov857B.G x * Real.log (Dinov857B.G x) ∂Dinov857B.base) ∧
      (∀ i : Fin 2 × Bool, MemLp (Dinov857B.coord i) 2
        (Measure.map Dinov857B.chart
          (Dinov857B.base.withDensity (fun x => ENNReal.ofReal (Dinov857B.G x))))) ∧
      Matrix.PosDef
        (fun i k : Fin 2 × Bool =>
          ProbabilityTheory.covariance (Dinov857B.coord i) (Dinov857B.coord k)
            (Measure.map Dinov857B.chart
              (Dinov857B.base.withDensity (fun x => ENNReal.ofReal (Dinov857B.G x))))) := by
    refine ⟨Dinov857B.measurable_G, Filter.Eventually.of_forall Dinov857B.G_nonneg, hlaw_prob,
      ?_, Dinov857B.integrable_entropy, le_rfl, ?_, hposdef⟩
    · rw [Dinov857B.law_eq, Dinov857B.actionLaw_eq]
      exact Dinov857B.map_actionProj
    · intro i
      rw [Dinov857B.law_eq]
      exact Dinov857B.memLp_coord i
  have hprod :
      (Dinov857B.G =ᵐ[Dinov857B.base] fun x => Dinov857B.r (fun j => (x j).2) / (2 * Real.pi) ^ 2) ∧
      ∃ a : Fin 2 → ℝ → ℝ,
        (∀ j : Fin 2, Measurable (a j) ∧ (∀ᵐ J ∂Dinov857B.actionVol, 0 ≤ a j J) ∧
          IsProbabilityMeasure (Dinov857B.actionVol.withDensity (fun J => ENNReal.ofReal (a j J)))) ∧
        (Dinov857B.r =ᵐ[Dinov857B.actionBase] fun J => Finset.prod Finset.univ (fun j : Fin 2 => a j (J j))) := by
    refine ⟨Filter.EventuallyEq.rfl, Dinov857B.a, fun j =>
      ⟨Dinov857B.measurable_a j, Filter.Eventually.of_forall (Dinov857B.a_nonneg j),
       Dinov857B.isProb_muAct j⟩, Filter.EventuallyEq.rfl⟩
  have hres := h2 s Dinov857B.r Dinov857B.G Dinov857B.measurable_r
    (Filter.Eventually.of_forall Dinov857B.r_nonneg) hact_prob hadm hprod
  obtain ⟨⟨ν, _, _, hunc⟩, _⟩ := hres
  have h0 : Real.sqrt
      (ProbabilityTheory.covariance (Dinov857B.coord (0, false)) (Dinov857B.coord (0, false))
        (Measure.map Dinov857B.chart Dinov857B.muLaw) *
       ProbabilityTheory.covariance (Dinov857B.coord (0, true)) (Dinov857B.coord (0, true))
        (Measure.map Dinov857B.chart Dinov857B.muLaw) -
       ProbabilityTheory.covariance (Dinov857B.coord (0, false)) (Dinov857B.coord (0, true))
        (Measure.map Dinov857B.chart Dinov857B.muLaw) *
       ProbabilityTheory.covariance (Dinov857B.coord (0, true)) (Dinov857B.coord (0, false))
        (Measure.map Dinov857B.chart Dinov857B.muLaw)) = ν := by
    have := hunc 0
    rw [Dinov857B.law_eq] at this
    exact this
  have h1 : Real.sqrt
      (ProbabilityTheory.covariance (Dinov857B.coord (1, false)) (Dinov857B.coord (1, false))
        (Measure.map Dinov857B.chart Dinov857B.muLaw) *
       ProbabilityTheory.covariance (Dinov857B.coord (1, true)) (Dinov857B.coord (1, true))
        (Measure.map Dinov857B.chart Dinov857B.muLaw) -
       ProbabilityTheory.covariance (Dinov857B.coord (1, false)) (Dinov857B.coord (1, true))
        (Measure.map Dinov857B.chart Dinov857B.muLaw) *
       ProbabilityTheory.covariance (Dinov857B.coord (1, true)) (Dinov857B.coord (1, false))
        (Measure.map Dinov857B.chart Dinov857B.muLaw)) = ν := by
    have := hunc 1
    rw [Dinov857B.law_eq] at this
    exact this
  rw [Dinov857B.cov_eq, Dinov857B.cov_eq, Dinov857B.cov_eq, Dinov857B.cov_eq] at h0 h1
  norm_num at h0 h1
  linarith
