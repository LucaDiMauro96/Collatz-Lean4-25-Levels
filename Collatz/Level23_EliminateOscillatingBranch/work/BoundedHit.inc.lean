namespace CollatzEliminateOscillating

/-- Every positive integer through 4096 has a hitting time at most 150,
extracted from the sixteen kernel certificates without a new search. -/
theorem exists_hit_time_le_150_of_pos_of_le_4096 {n : ℕ}
    (hn : 1 ≤ n) (hmax : n ≤ 4096) :
    ∃ k : ℕ, k ≤ 150 ∧ acceleratedOrbit n k = 1 := by
  by_cases h256 : n ≤ 256
  · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_1_256
      (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
  · by_cases h512 : n ≤ 512
    · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_257_256
        (List.mem_range'.mpr ⟨n - 257, by omega, by omega⟩)
    · by_cases h768 : n ≤ 768
      · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_513_256
          (List.mem_range'.mpr ⟨n - 513, by omega, by omega⟩)
      · by_cases h1024 : n ≤ 1024
        · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_769_256
            (List.mem_range'.mpr ⟨n - 769, by omega, by omega⟩)
        · by_cases h1280 : n ≤ 1280
          · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_1025_256
              (List.mem_range'.mpr ⟨n - 1025, by omega, by omega⟩)
          · by_cases h1536 : n ≤ 1536
            · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_1281_256
                (List.mem_range'.mpr ⟨n - 1281, by omega, by omega⟩)
            · by_cases h1792 : n ≤ 1792
              · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_1537_256
                  (List.mem_range'.mpr ⟨n - 1537, by omega, by omega⟩)
              · by_cases h2048 : n ≤ 2048
                · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_1793_256
                    (List.mem_range'.mpr ⟨n - 1793, by omega, by omega⟩)
                · by_cases h2304 : n ≤ 2304
                  · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_2049_256
                      (List.mem_range'.mpr ⟨n - 2049, by omega, by omega⟩)
                  · by_cases h2560 : n ≤ 2560
                    · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_2305_256
                        (List.mem_range'.mpr ⟨n - 2305, by omega, by omega⟩)
                    · by_cases h2816 : n ≤ 2816
                      · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_2561_256
                          (List.mem_range'.mpr ⟨n - 2561, by omega, by omega⟩)
                      · by_cases h3072 : n ≤ 3072
                        · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_2817_256
                            (List.mem_range'.mpr ⟨n - 2817, by omega, by omega⟩)
                        · by_cases h3328 : n ≤ 3328
                          · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_3073_256
                              (List.mem_range'.mpr ⟨n - 3073, by omega, by omega⟩)
                          · by_cases h3584 : n ≤ 3584
                            · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_3329_256
                                (List.mem_range'.mpr ⟨n - 3329, by omega, by omega⟩)
                            · by_cases h3840 : n ≤ 3840
                              · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_3585_256
                                  (List.mem_range'.mpr ⟨n - 3585, by omega, by omega⟩)
                              · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_3841_256
                                  (List.mem_range'.mpr ⟨n - 3841, by omega, by omega⟩)

end CollatzEliminateOscillating
