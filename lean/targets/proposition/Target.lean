import Mathlib

open MeasureTheory Set in
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let Actions := Fin n → ℝ
    let Coordinates := Fin n → ℝ × ℝ
    let Index := Fin n × Bool
    let angleVolume : Measure ℝ := volume.restrict (Ico (-Real.pi) Real.pi)
    let actionVolume : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    let base : Measure Coordinates :=
      Measure.pi (fun _ : Fin n => angleVolume.prod actionVolume)
    let actionBase : Measure Actions := Measure.pi (fun _ : Fin n => actionVolume)
    let law (f : Coordinates → ℝ) : Measure Coordinates :=
      base.withDensity (fun x => ENNReal.ofReal (f x))
    let actionLaw (r : Actions → ℝ) : Measure Actions :=
      actionBase.withDensity (fun J => ENNReal.ofReal (r J))
    let actionProjection (x : Coordinates) : Actions := fun j => (x j).2
    let chart (x : Coordinates) : Coordinates := fun j =>
      let radius := Real.sqrt (2 * (x j).2)
      (radius * Real.sin (x j).1, radius * Real.cos (x j).1)
    let cartesianLaw (f : Coordinates → ℝ) : Measure Coordinates :=
      Measure.map chart (law f)
    let coord (i : Index) (x : Coordinates) : ℝ :=
      if i.2 then (x i.1).2 else (x i.1).1
    let covariance (f : Coordinates → ℝ) : Matrix Index Index ℝ := fun i k =>
      ProbabilityTheory.covariance (coord i) (coord k) (cartesianLaw f)
    let entropy (f : Coordinates → ℝ) : ℝ :=
      -(∫ x, f x * Real.log (f x) ∂base)
    let admissible (s : ℝ) (r : Actions → ℝ) (f : Coordinates → ℝ) : Prop :=
      Measurable f ∧ (∀ᵐ x ∂base, 0 ≤ f x) ∧ IsProbabilityMeasure (law f) ∧
      Measure.map actionProjection (law f) = actionLaw r ∧
      Integrable (fun x => f x * Real.log (f x)) base ∧ s ≤ entropy f ∧
      (∀ i : Index, MemLp (coord i) 2 (cartesianLaw f)) ∧ (covariance f).PosDef
    let phaseUniformProduct (r : Actions → ℝ) (g : Coordinates → ℝ) : Prop :=
      (g =ᵐ[base] fun x => r (actionProjection x) / (2 * Real.pi) ^ n) ∧
      ∃ a : Fin n → ℝ → ℝ,
        (∀ j : Fin n, Measurable (a j) ∧ (∀ᵐ J ∂actionVolume, 0 ≤ a j J) ∧
          IsProbabilityMeasure (actionVolume.withDensity (fun J => ENNReal.ofReal (a j J)))) ∧
        (r =ᵐ[actionBase] fun J => Finset.prod Finset.univ (fun j : Fin n => a j (J j)))
    let omega : Matrix Index Index ℝ := fun i k =>
      if i.1 = k.1 then
        if i.2 = k.2 then 0 else if i.2 then -1 else 1
      else 0
    let uniformSpectrum (ν : ℝ) (f : Coordinates → ℝ) : Prop :=
      ∃ S : Matrix Index Index ℝ,
        S * omega * S.transpose = omega ∧
        S * covariance f * S.transpose = Matrix.diagonal (fun _ : Index => ν)
    let uncertainty (f : Coordinates → ℝ) (j : Fin n) : ℝ :=
      let C := covariance f
      Real.sqrt (C (j, false) (j, false) * C (j, true) (j, true) -
        C (j, false) (j, true) * C (j, true) (j, false))
    ∀ (s : ℝ) (r : Actions → ℝ) (G : Coordinates → ℝ),
      Measurable r → (∀ᵐ J ∂actionBase, 0 ≤ r J) → IsProbabilityMeasure (actionLaw r) →
      admissible s r G → phaseUniformProduct r G →
      (∃ ν : ℝ, 0 < ν ∧ uniformSpectrum ν G ∧ ∀ j : Fin n, uncertainty G j = ν) ∧
      (∀ (ν : ℝ) (F : Coordinates → ℝ), 0 < ν → admissible s r F →
        uniformSpectrum ν F → (∀ j : Fin n, uncertainty F j = ν) → law F = law G)
