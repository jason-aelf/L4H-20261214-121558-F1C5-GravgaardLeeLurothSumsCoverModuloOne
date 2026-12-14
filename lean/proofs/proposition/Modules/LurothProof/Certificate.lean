import Mathlib

namespace LurothCertificate

/-- Each index specifies a closed interval and a positive ratio of the two cylinder scales. -/
inductive Index where
  | i0
  | i1
  | i2
  | i3
  | i4
  | i5
  | i6
  | i7
  | i8
  | i9
  | i10
  | i11
  | i12
  | i13
  | i14
  | i15
  | i16
  | i17
  | i18
  | i19
  | i20
  | i21
  | i22
  | i23
  | i24
  | i25
  | i26
  | i27
  | i28
  | i29
  | i30
  | i31
  | i32
  | i33
  | i34
  | i35
  | i36
  | i37

noncomputable def ratio : Index → ℝ
  | .i0 => 1
  | .i1 => 6
  | .i2 => 2
  | .i3 => (1 / 2)
  | .i4 => 12
  | .i5 => 4
  | .i6 => 3
  | .i7 => (1 / 3)
  | .i8 => (2 / 3)
  | .i9 => (3 / 2)
  | .i10 => (4 / 3)
  | .i11 => 3
  | .i12 => (3 / 4)
  | .i13 => (1 / 2)
  | .i14 => (1 / 4)
  | .i15 => (1 / 2)
  | .i16 => (3 / 2)
  | .i17 => (9 / 2)
  | .i18 => (1 / 8)
  | .i19 => (9 / 2)
  | .i20 => 3
  | .i21 => 9
  | .i22 => (9 / 4)
  | .i23 => (1 / 4)
  | .i24 => (9 / 4)
  | .i25 => (1 / 4)
  | .i26 => (9 / 2)
  | .i27 => (9 / 8)
  | .i28 => (9 / 8)
  | .i29 => (3 / 2)
  | .i30 => (3 / 8)
  | .i31 => (3 / 16)
  | .i32 => (9 / 4)
  | .i33 => (9 / 8)
  | .i34 => (3 / 16)
  | .i35 => (9 / 8)
  | .i36 => (27 / 4)
  | .i37 => (9 / 16)

noncomputable def lower : Index → ℝ
  | .i0 => (80667 / 112640)
  | .i1 => (258587 / 112640)
  | .i2 => (2685 / 2816)
  | .i3 => (89619 / 112640)
  | .i4 => (209413 / 56320)
  | .i5 => (168129 / 112640)
  | .i6 => (312401 / 112640)
  | .i7 => (41611 / 84480)
  | .i8 => (196787 / 337920)
  | .i9 => (143309 / 112640)
  | .i10 => (211127 / 168960)
  | .i11 => (10871 / 7040)
  | .i12 => (52507 / 56320)
  | .i13 => (61211 / 112640)
  | .i14 => (8963 / 11264)
  | .i15 => (16641 / 28160)
  | .i16 => (97367 / 112640)
  | .i17 => (21391 / 5632)
  | .i18 => (43543 / 56320)
  | .i19 => (52367 / 11264)
  | .i20 => (70903 / 56320)
  | .i21 => (179239 / 56320)
  | .i22 => (4355 / 2816)
  | .i23 => (12293 / 22528)
  | .i24 => (13507 / 5632)
  | .i25 => (7151 / 14080)
  | .i26 => (117847 / 56320)
  | .i27 => (13969 / 14080)
  | .i28 => (7171 / 5632)
  | .i29 => (117827 / 112640)
  | .i30 => (6803 / 7040)
  | .i31 => (34723 / 56320)
  | .i32 => (7259 / 7040)
  | .i33 => (19139 / 11264)
  | .i34 => (4789 / 10240)
  | .i35 => (45307 / 56320)
  | .i36 => (318167 / 112640)
  | .i37 => (8003 / 7040)

noncomputable def upper : Index → ℝ
  | .i0 => 2
  | .i1 => (225253 / 56320)
  | .i2 => 3
  | .i3 => (3 / 2)
  | .i4 => (394093 / 56320)
  | .i5 => 5
  | .i6 => 4
  | .i7 => (4 / 3)
  | .i8 => (5 / 3)
  | .i9 => (5 / 2)
  | .i10 => (7 / 3)
  | .i11 => (56299 / 22528)
  | .i12 => (7 / 4)
  | .i13 => (61741 / 112640)
  | .i14 => (98531 / 112640)
  | .i15 => (1535 / 2048)
  | .i16 => (112619 / 112640)
  | .i17 => (494489 / 112640)
  | .i18 => (24631 / 28160)
  | .i19 => (278449 / 56320)
  | .i20 => (29065 / 22528)
  | .i21 => (11261 / 2816)
  | .i22 => (30139 / 14080)
  | .i23 => (8447 / 11264)
  | .i24 => (303473 / 112640)
  | .i25 => (953 / 1760)
  | .i26 => (36605 / 11264)
  | .i27 => (57241 / 56320)
  | .i28 => (44201 / 28160)
  | .i29 => (28141 / 22528)
  | .i30 => (11 / 8)
  | .i31 => (1805 / 2816)
  | .i32 => (11639 / 11264)
  | .i33 => (52001 / 28160)
  | .i34 => (13271 / 28160)
  | .i35 => (46633 / 56320)
  | .i36 => (334529 / 112640)
  | .i37 => (72349 / 56320)

def Inside (i : Index) (z : ℝ) : Prop :=
  lower i ≤ z ∧ z ≤ upper i

theorem ratio_bounds (i : Index) : 1 / 16 ≤ ratio i ∧ ratio i ≤ 12 := by
  cases i <;> norm_num [ratio]

theorem interval_bounds (i : Index) : 0 ≤ lower i ∧ upper i ≤ 1 + ratio i := by
  cases i <;> norm_num [lower, upper, ratio]

theorem root_inside {z : ℝ} (hz : z ∈ Set.Icc (1 : ℝ) 2) : Inside .i0 z := by
  rcases hz with ⟨hl, hu⟩
  norm_num [Inside, lower, upper]
  constructor
  · linarith
  · exact hu

/-- A step prepends one digit to one side of the weighted sum. -/
inductive Step (i j : Index) (z w : ℝ) : Prop where
  | left (d : ℕ) (lo : 2 ≤ d) (hi : d ≤ 3)
      (scale : ratio j = ratio i * ((d : ℝ) * (d - 1)))
      (value : z = 1 / (d : ℝ) + w / ((d : ℝ) * (d - 1))) : Step i j z w
  | right (d : ℕ) (lo : 2 ≤ d) (hi : d ≤ 4)
      (scale : ratio j = ratio i / ((d : ℝ) * (d - 1)))
      (value : z = ratio i / (d : ℝ) + w) : Step i j z w

/-- The intervals are covered by affine images of other intervals in the certificate. -/
theorem next (i : Index) {z : ℝ} (hz : Inside i z) :
    ∃ j w, Inside j w ∧ Step i j z w := by
  cases i with
  | i0 =>
    change (80667 / 112640) ≤ z ∧ z ≤ 2 at hz
    by_cases h0 : z ≤ (112631 / 112640)
    · refine ⟨.i1, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
      · change (258587 / 112640) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ (225253 / 56320)
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.left 3 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i2, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (2685 / 2816) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ 3
      exact ⟨by linarith only [le_of_not_ge h0], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i1 =>
    change (258587 / 112640) ≤ z ∧ z ≤ (225253 / 56320) at hz
    by_cases h0 : z ≤ 3
    · refine ⟨.i3, z - (3 / 2), ?_, ?_⟩
      · change (89619 / 112640) ≤ z - (3 / 2) ∧ z - (3 / 2) ≤ (3 / 2)
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.right 4 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i0, z - 2, ?_, ?_⟩
    · change (80667 / 112640) ≤ z - 2 ∧ z - 2 ≤ 2
      exact ⟨by linarith only [le_of_not_ge h0], by linarith only [hz.2]⟩
    · apply Step.right 3 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i2 =>
    change (2685 / 2816) ≤ z ∧ z ≤ 3 at hz
    by_cases h0 : z ≤ (168911 / 112640)
    · refine ⟨.i4, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
      · change (209413 / 56320) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ (394093 / 56320)
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.left 3 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i5, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (168129 / 112640) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ 5
      exact ⟨by linarith only [le_of_not_ge h0], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i3 =>
    change (89619 / 112640) ≤ z ∧ z ≤ (3 / 2) at hz
    by_cases h0 : z ≤ 1
    · refine ⟨.i6, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
      · change (312401 / 112640) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ 4
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.left 3 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i0, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (80667 / 112640) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ 2
      exact ⟨by linarith only [le_of_not_ge h0], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i4 =>
    change (209413 / 56320) ≤ z ∧ z ≤ (394093 / 56320) at hz
    by_cases h0 : z ≤ 5
    · refine ⟨.i0, z - 3, ?_, ?_⟩
      · change (80667 / 112640) ≤ z - 3 ∧ z - 3 ≤ 2
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.right 4 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i2, z - 4, ?_, ?_⟩
    · change (2685 / 2816) ≤ z - 4 ∧ z - 4 ≤ 3
      exact ⟨by linarith only [le_of_not_ge h0], by linarith only [hz.2]⟩
    · apply Step.right 3 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i5 =>
    change (168129 / 112640) ≤ z ∧ z ≤ 5 at hz
    by_cases h0 : z ≤ (7 / 3)
    · refine ⟨.i7, z - 1, ?_, ?_⟩
      · change (41611 / 84480) ≤ z - 1 ∧ z - 1 ≤ (4 / 3)
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.right 4 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    by_cases h1 : z ≤ 3
    · refine ⟨.i8, z - (4 / 3), ?_, ?_⟩
      · change (196787 / 337920) ≤ z - (4 / 3) ∧ z - (4 / 3) ≤ (5 / 3)
        exact ⟨by linarith only [le_of_not_ge h0], by linarith only [h1]⟩
      · apply Step.right 3 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i2, z - 2, ?_, ?_⟩
    · change (2685 / 2816) ≤ z - 2 ∧ z - 2 ≤ 3
      exact ⟨by linarith only [le_of_not_ge h1], by linarith only [hz.2]⟩
    · apply Step.right 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i6 =>
    change (312401 / 112640) ≤ z ∧ z ≤ 4 at hz
    refine ⟨.i9, z - (3 / 2), ?_, ?_⟩
    · change (143309 / 112640) ≤ z - (3 / 2) ∧ z - (3 / 2) ≤ (5 / 2)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.right 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i7 =>
    change (41611 / 84480) ≤ z ∧ z ≤ (4 / 3) at hz
    by_cases h0 : z ≤ (5 / 6)
    · refine ⟨.i2, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
      · change (2685 / 2816) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ 3
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.left 3 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i8, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (196787 / 337920) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (5 / 3)
      exact ⟨by linarith only [le_of_not_ge h0], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i8 =>
    change (196787 / 337920) ≤ z ∧ z ≤ (5 / 3) at hz
    by_cases h0 : z ≤ (7 / 6)
    · refine ⟨.i5, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
      · change (168129 / 112640) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ 5
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.left 3 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i10, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (211127 / 168960) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (7 / 3)
      exact ⟨by linarith only [le_of_not_ge h0], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i9 =>
    change (143309 / 112640) ≤ z ∧ z ≤ (5 / 2) at hz
    by_cases h0 : z ≤ (78827 / 45056)
    · refine ⟨.i11, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
      · change (10871 / 7040) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (56299 / 22528)
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.left 2 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i12, z - (3 / 4), ?_, ?_⟩
    · change (52507 / 56320) ≤ z - (3 / 4) ∧ z - (3 / 4) ≤ (7 / 4)
      exact ⟨by linarith only [le_of_not_ge h0], by linarith only [hz.2]⟩
    · apply Step.right 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i10 =>
    change (211127 / 168960) ≤ z ∧ z ≤ (7 / 3) at hz
    refine ⟨.i8, z - (2 / 3), ?_, ?_⟩
    · change (196787 / 337920) ≤ z - (2 / 3) ∧ z - (2 / 3) ≤ (5 / 3)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.right 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i11 =>
    change (10871 / 7040) ≤ z ∧ z ≤ (56299 / 22528) at hz
    by_cases h0 : z ≤ (174381 / 112640)
    · refine ⟨.i13, z - 1, ?_, ?_⟩
      · change (61211 / 112640) ≤ z - 1 ∧ z - 1 ≤ (61741 / 112640)
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.right 3 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    by_cases h1 : z ≤ (183011 / 112640)
    · refine ⟨.i14, z - (3 / 4), ?_, ?_⟩
      · change (8963 / 11264) ≤ z - (3 / 4) ∧ z - (3 / 4) ≤ (98531 / 112640)
        exact ⟨by linarith only [le_of_not_ge h0], by linarith only [h1]⟩
      · apply Step.right 4 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    by_cases h2 : z ≤ (3583 / 2048)
    · refine ⟨.i15, z - 1, ?_, ?_⟩
      · change (16641 / 28160) ≤ z - 1 ∧ z - 1 ≤ (1535 / 2048)
        exact ⟨by linarith only [le_of_not_ge h1], by linarith only [h2]⟩
      · apply Step.right 3 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i1, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (258587 / 112640) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (225253 / 56320)
      exact ⟨by linarith only [le_of_not_ge h2], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i12 =>
    change (52507 / 56320) ≤ z ∧ z ≤ (7 / 4) at hz
    by_cases h0 : z ≤ (225259 / 225280)
    · refine ⟨.i16, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
      · change (97367 / 112640) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (112619 / 112640)
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.left 2 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    by_cases h1 : z ≤ (239923 / 225280)
    · refine ⟨.i17, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
      · change (21391 / 5632) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ (494489 / 112640)
        exact ⟨by linarith only [le_of_not_ge h0], by linarith only [h1]⟩
      · apply Step.left 3 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    by_cases h2 : z ≤ (31671 / 28160)
    · refine ⟨.i18, z - (1 / 4), ?_, ?_⟩
      · change (43543 / 56320) ≤ z - (1 / 4) ∧ z - (1 / 4) ≤ (24631 / 28160)
        exact ⟨by linarith only [le_of_not_ge h1], by linarith only [h2]⟩
      · apply Step.right 3 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    by_cases h3 : z ≤ (130363 / 112640)
    · refine ⟨.i19, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
      · change (52367 / 11264) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ (278449 / 56320)
        exact ⟨by linarith only [le_of_not_ge h2], by linarith only [h3]⟩
      · apply Step.left 3 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i9, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (143309 / 112640) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (5 / 2)
      exact ⟨by linarith only [le_of_not_ge h3], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i13 =>
    change (61211 / 112640) ≤ z ∧ z ≤ (61741 / 112640) at hz
    refine ⟨.i20, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
    · change (70903 / 56320) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ (29065 / 22528)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 3 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i14 =>
    change (8963 / 11264) ≤ z ∧ z ≤ (98531 / 112640) at hz
    refine ⟨.i15, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (16641 / 28160) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (1535 / 2048)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i15 =>
    change (16641 / 28160) ≤ z ∧ z ≤ (1535 / 2048) at hz
    refine ⟨.i11, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
    · change (10871 / 7040) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ (56299 / 22528)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 3 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i16 =>
    change (97367 / 112640) ≤ z ∧ z ≤ (112619 / 112640) at hz
    refine ⟨.i21, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
    · change (179239 / 56320) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ (11261 / 2816)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 3 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i17 =>
    change (21391 / 5632) ≤ z ∧ z ≤ (494489 / 112640) at hz
    refine ⟨.i22, z - (9 / 4), ?_, ?_⟩
    · change (4355 / 2816) ≤ z - (9 / 4) ∧ z - (9 / 4) ≤ (30139 / 14080)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.right 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i18 =>
    change (43543 / 56320) ≤ z ∧ z ≤ (24631 / 28160) at hz
    refine ⟨.i23, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (12293 / 22528) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (8447 / 11264)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i19 =>
    change (52367 / 11264) ≤ z ∧ z ≤ (278449 / 56320) at hz
    refine ⟨.i24, z - (9 / 4), ?_, ?_⟩
    · change (13507 / 5632) ≤ z - (9 / 4) ∧ z - (9 / 4) ≤ (303473 / 112640)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.right 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i20 =>
    change (70903 / 56320) ≤ z ∧ z ≤ (29065 / 22528) at hz
    refine ⟨.i25, z - (3 / 4), ?_, ?_⟩
    · change (7151 / 14080) ≤ z - (3 / 4) ∧ z - (3 / 4) ≤ (953 / 1760)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.right 4 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i21 =>
    change (179239 / 56320) ≤ z ∧ z ≤ (11261 / 2816) at hz
    refine ⟨.i12, z - (9 / 4), ?_, ?_⟩
    · change (52507 / 56320) ≤ z - (9 / 4) ∧ z - (9 / 4) ≤ (7 / 4)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.right 4 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i22 =>
    change (4355 / 2816) ≤ z ∧ z ≤ (30139 / 14080) at hz
    by_cases h0 : z ≤ (47869 / 22528)
    · refine ⟨.i26, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
      · change (117847 / 56320) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (36605 / 11264)
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.left 2 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i27, z - (9 / 8), ?_, ?_⟩
    · change (13969 / 14080) ≤ z - (9 / 8) ∧ z - (9 / 8) ≤ (57241 / 56320)
      exact ⟨by linarith only [le_of_not_ge h0], by linarith only [hz.2]⟩
    · apply Step.right 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i23 =>
    change (12293 / 22528) ≤ z ∧ z ≤ (8447 / 11264) at hz
    refine ⟨.i9, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
    · change (143309 / 112640) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ (5 / 2)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 3 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i24 =>
    change (13507 / 5632) ≤ z ∧ z ≤ (303473 / 112640) at hz
    refine ⟨.i28, z - (9 / 8), ?_, ?_⟩
    · change (7171 / 5632) ≤ z - (9 / 8) ∧ z - (9 / 8) ≤ (44201 / 28160)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.right 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i25 =>
    change (7151 / 14080) ≤ z ∧ z ≤ (953 / 1760) at hz
    refine ⟨.i29, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
    · change (117827 / 112640) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ (28141 / 22528)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 3 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i26 =>
    change (117847 / 56320) ≤ z ∧ z ≤ (36605 / 11264) at hz
    by_cases h0 : z ≤ (5 / 2)
    · refine ⟨.i30, z - (9 / 8), ?_, ?_⟩
      · change (6803 / 7040) ≤ z - (9 / 8) ∧ z - (9 / 8) ≤ (11 / 8)
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.right 4 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i12, z - (3 / 2), ?_, ?_⟩
    · change (52507 / 56320) ≤ z - (3 / 2) ∧ z - (3 / 2) ≤ (7 / 4)
      exact ⟨by linarith only [le_of_not_ge h0], by linarith only [hz.2]⟩
    · apply Step.right 3 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i27 =>
    change (13969 / 14080) ≤ z ∧ z ≤ (57241 / 56320) at hz
    by_cases h0 : z ≤ (2861 / 2816)
    · refine ⟨.i31, z - (3 / 8), ?_, ?_⟩
      · change (34723 / 56320) ≤ z - (3 / 8) ∧ z - (3 / 8) ≤ (1805 / 2816)
        exact ⟨by linarith only [hz.1], by linarith only [h0]⟩
      · apply Step.right 3 (by decide) (by decide)
        · norm_num [ratio]
        · norm_num [ratio]
    refine ⟨.i32, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (7259 / 7040) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (11639 / 11264)
      exact ⟨by linarith only [le_of_not_ge h0], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i28 =>
    change (7171 / 5632) ≤ z ∧ z ≤ (44201 / 28160) at hz
    refine ⟨.i22, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (4355 / 2816) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (30139 / 14080)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i29 =>
    change (117827 / 112640) ≤ z ∧ z ≤ (28141 / 22528) at hz
    refine ⟨.i23, z - (1 / 2), ?_, ?_⟩
    · change (12293 / 22528) ≤ z - (1 / 2) ∧ z - (1 / 2) ≤ (8447 / 11264)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.right 3 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i30 =>
    change (6803 / 7040) ≤ z ∧ z ≤ (11 / 8) at hz
    refine ⟨.i12, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (52507 / 56320) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (7 / 4)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i31 =>
    change (34723 / 56320) ≤ z ∧ z ≤ (1805 / 2816) at hz
    refine ⟨.i33, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
    · change (19139 / 11264) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ (52001 / 28160)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 3 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i32 =>
    change (7259 / 7040) ≤ z ∧ z ≤ (11639 / 11264) at hz
    refine ⟨.i34, z - (9 / 16), ?_, ?_⟩
    · change (4789 / 10240) ≤ z - (9 / 16) ∧ z - (9 / 16) ≤ (13271 / 28160)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.right 4 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i33 =>
    change (19139 / 11264) ≤ z ∧ z ≤ (52001 / 28160) at hz
    refine ⟨.i24, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (13507 / 5632) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (303473 / 112640)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i34 =>
    change (4789 / 10240) ≤ z ∧ z ≤ (13271 / 28160) at hz
    refine ⟨.i35, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
    · change (45307 / 56320) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ (46633 / 56320)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 3 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i35 =>
    change (45307 / 56320) ≤ z ∧ z ≤ (46633 / 56320) at hz
    refine ⟨.i36, 6 * (z - (1 / 3 : ℝ)), ?_, ?_⟩
    · change (318167 / 112640) ≤ 6 * (z - (1 / 3 : ℝ)) ∧ 6 * (z - (1 / 3 : ℝ)) ≤ (334529 / 112640)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 3 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i36 =>
    change (318167 / 112640) ≤ z ∧ z ≤ (334529 / 112640) at hz
    refine ⟨.i37, z - (27 / 16), ?_, ?_⟩
    · change (8003 / 7040) ≤ z - (27 / 16) ∧ z - (27 / 16) ≤ (72349 / 56320)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.right 4 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]
  | i37 =>
    change (8003 / 7040) ≤ z ∧ z ≤ (72349 / 56320) at hz
    refine ⟨.i28, 2 * (z - (1 / 2 : ℝ)), ?_, ?_⟩
    · change (7171 / 5632) ≤ 2 * (z - (1 / 2 : ℝ)) ∧ 2 * (z - (1 / 2 : ℝ)) ≤ (44201 / 28160)
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    · apply Step.left 2 (by decide) (by decide)
      · norm_num [ratio]
      · norm_num [ratio]

end LurothCertificate
