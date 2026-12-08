-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Combinatorics.FishburnTenThirteen.FishburnTenThirteen

open D5.S3.Combinatorics Fishburn

private theorem occurs_iff (pattern word : List ℕ) :
    EggeFishburnTenThirteen.occurs pattern word ↔ Nonnesting.NonnestingDefs.Occurs pattern word := by
  simp [EggeFishburnTenThirteen.occurs, Nonnesting.NonnestingDefs.Occurs, Nonnesting.NonnestingDefs.letters,
    ArrowWilfDefs.Contains]

private theorem avoiders_eq (n : ℕ) (patterns : List (List ℕ)) :
    EggeFishburnTenThirteen.avoiders n patterns = FishburnDefs.avoiders n patterns := by
  ext word
  simp only [EggeFishburnTenThirteen.avoiders, FishburnDefs.avoiders, Set.mem_ofPred_eq, EggeFishburnTenThirteen.isFishburn,
    FishburnDefs.IsFishburn, occurs_iff]

private theorem target_iff_claim1013 :
    wishpool_target_prop ↔ FishburnCatalanBinomialDefs.claim1013 := by
  unfold wishpool_target_prop FishburnCatalanBinomialDefs.claim1013
  simp only [avoiders_eq, EggeFishburnTenThirteen.binomialCatalan, FishburnCatalanBinomialDefs.binomialCatalan]
  constructor
  · intro target n hn
    obtain ⟨hab, hb⟩ := target n hn
    exact ⟨hab.trans hb, hb⟩
  · intro claim n hn
    obtain ⟨ha, hb⟩ := claim n hn
    exact ⟨ha.trans hb.symm, hb⟩

theorem wishpool_solution : wishpool_target_prop :=
  target_iff_claim1013.mpr
    D5.S3.Combinatorics.FishburnTenThirteen.FishburnTenThirteen.result
